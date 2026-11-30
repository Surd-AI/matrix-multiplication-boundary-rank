"""Install pinned upstream objects for the large-square accessors."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent

def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("Upstream object failed SHA-256 verification")
    return data

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-directory", type=Path, help="Offline mirror with the paths in sources.json")
    mirror = parser.parse_args().from_directory
    cache = {}
    for record in json.loads((ROOT / "sources.json").read_bytes()):
        dest = ROOT / record["path"]
        if mirror:
            data = (mirror / record["path"]).read_bytes()
            if record["mode"] == "gzip":
                data = gzip.decompress(data)
        else:
            url = record["url"]
            if url not in cache:
                with urlopen(url, timeout=120) as response:
                    cache[url] = response.read()
            data = cache[url]
            if record["mode"] == "tar":
                with tarfile.open(fileobj=io.BytesIO(checked(data, record["archive_sha256"]))) as archive:
                    data = archive.extractfile(record["member"]).read()
        checked(data, record["sha256"])
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(gzip.compress(data, mtime=0) if record["mode"] == "gzip" else data)
        print(record["path"])

if __name__ == "__main__":
    main()
