param([int[]]$Sides, [switch]$Leaves)
$ErrorActionPreference = "Stop"
Add-Type -Path (Join-Path $PSScriptRoot "CheckSquare.cs")
$rows = Get-Content (Join-Path $PSScriptRoot "squares.json") -Raw | ConvertFrom-Json
foreach ($row in $rows.PSObject.Properties) {
    $n = [int]$row.Name
    if ($Sides -and $n -notin $Sides) { continue }
    $entry = $row.Value
    $path = Join-Path $PSScriptRoot $entry.file
    if ((Get-FileHash $path).Hash -ne $entry.sha256) { throw "Invalid digest at side $n" }
    $tmp = [IO.Path]::GetTempFileName()
    try {
        $inputFile = [IO.File]::OpenRead($path)
        $zip = [IO.Compression.GZipStream]::new($inputFile,[IO.Compression.CompressionMode]::Decompress)
        $outputFile = [IO.File]::Create($tmp)
        try {
            if ($n -ne 15) {
                $header = [IO.BinaryWriter]::new($outputFile,[Text.Encoding]::UTF8,$true)
                $header.Write([int]$n)
                $header.Write([int]$entry.rank)
                $header.Dispose()
            }
            $zip.CopyTo($outputFile)
        } finally { $outputFile.Dispose(); $zip.Dispose(); $inputFile.Dispose() }
        $count = [CheckSquare]::Verify($tmp,$n,$entry.rank)
        if ($count -ne $entry.coefficients) { throw "Count mismatch at side $n" }
        Write-Output "Side $n verified $count coefficients"
    } finally { [IO.File]::Delete($tmp) }
}
if ($Leaves) {
    Add-Type -Path (Join-Path $PSScriptRoot "CheckLeaf.cs")
    foreach ($entry in (Get-Content (Join-Path $PSScriptRoot "leaf-checks.json") -Raw | ConvertFrom-Json)) {
        $path = Join-Path $PSScriptRoot $entry.file
        if ((Get-FileHash $path).Hash -ne $entry.sha256) { throw "Invalid leaf digest" }
        $count = [CheckLeaf]::Verify($path,61,$entry.rank,$entry.tag)
        if ($count -ne $entry.checked_coefficients) { throw "Leaf mismatch" }
        Write-Output "Mask $($entry.tag) verified $count coefficients"
    }
}
