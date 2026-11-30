"""Build deterministic public archives and verify their payloads before release."""
import argparse
import gzip
import hashlib
import io
from pathlib import Path
import shutil
import tarfile
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
PROJECT = "matrix-multiplication-boundary-rank"
ARXIV = "matrix-shells-arxiv.tar.gz"
PDF = "matrix-shells-paper.pdf"
REPO = PROJECT + ".zip"


def public_files():
    names = {"README.md", "CITATION.cff", ".gitignore", ".gitattributes",
             ".github/workflows/verify.yml", "paper/main.pdf", "paper/main.tex"}
    for folder, suffixes in {
        "scripts": {".py"}, "src": {".py"}, "docs": {".md"},
        "examples": {".json"}, "certificates": {".json"},
    }.items():
        names.update(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).iterdir()
                     if p.is_file() and p.suffix in suffixes)
    for folder in ("lean", "exponent"):
        names.update(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob("*")
                     if p.is_file() and ".lake" not in p.parts
                     and (p.name == "lean-toolchain" or p.suffix in {".lean", ".toml", ".txt", ".json", ".py", ".md"})
                     and p.name != "lake-manifest.json")
    manifest = ROOT / "artifacts" / "MANIFEST.sha256"
    names.add("artifacts/MANIFEST.sha256")
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, relative = line.split("  ", 1)
        path = (manifest.parent / relative).resolve()
        if not path.is_relative_to(manifest.parent) or sha(path.read_bytes()) != digest:
            raise ValueError(f"Artifact manifest mismatch: {relative}")
        names.add(path.relative_to(ROOT).as_posix())
    if (ROOT/"LICENSE").is_file():
        names.add("LICENSE")
    return {name: (ROOT/name).read_bytes() for name in sorted(names)}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def package(out):
    if out.resolve().is_relative_to(ROOT):
        raise ValueError("Choose an output directory outside the public repository.")
    out.mkdir(parents=True, exist_ok=True)
    payload = public_files()
    source = payload["paper/main.tex"]
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        stage = Path(tmp)
        with (stage/ARXIV).open("wb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
                with tarfile.open(mode="w", fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
                    item = tarfile.TarInfo("main.tex")
                    item.size = len(source)
                    item.mode = 0o644
                    tar.addfile(item, io.BytesIO(source))
        with tarfile.open(stage/ARXIV) as tar:
            assert tar.getnames() == ["main.tex"]
            assert tar.extractfile("main.tex").read() == source

        (stage/PDF).write_bytes(payload["paper/main.pdf"])
        with zipfile.ZipFile(stage/REPO, "w") as z:
            for path, data in payload.items():
                info = zipfile.ZipInfo(f"{PROJECT}/{path}", (2026,11,29,0,0,0))
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
        with zipfile.ZipFile(stage/REPO) as z:
            assert not z.testzip()
            assert len(z.namelist()) == len(payload)
            for path, data in payload.items():
                assert z.read(f"{PROJECT}/{path}") == data

        artifacts = (ARXIV, PDF, REPO)
        manifest = "".join(f"{sha((stage/name).read_bytes())}  {name}\n" for name in artifacts)
        (stage/"SHA256SUMS").write_bytes(manifest.encode("ascii"))
        names = (*artifacts, "SHA256SUMS")
        backup = stage/"previous"
        backup.mkdir()
        replaced = []
        try:
            for name in names:
                if (out/name).exists():
                    shutil.copyfile(out/name, backup/name)
                (stage/name).replace(out/name)
                replaced.append(name)
        except OSError:
            # A reader can hold the previous PDF open on Windows. Keep that
            # edition's source and manifest together if any update fails.
            for name in reversed(replaced):
                if (backup/name).exists():
                    (backup/name).replace(out/name)
                else:
                    (out/name).unlink()
            raise
        for name in names:
            print(out/name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT.parent/"release")
    package(parser.parse_args().out.resolve())
