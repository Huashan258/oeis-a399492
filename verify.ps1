param([Parameter(Mandatory=$true)][string]$FormalConjectures)
$ErrorActionPreference = "Stop"
$env:LEAN_ABORT_ON_PANIC = "1"
Push-Location -LiteralPath $FormalConjectures
try {
    $head = git rev-parse HEAD
    if ($head -ne "9097e2f90e66d2f6244209cb1c07f7120d17ec53") { throw "Unexpected formal-conjectures revision" }
    foreach ($name in "Corridor","Sieve","Excursion","Stream","ReturnBand","Overlap","Ascent","Leaders","Paired","Divisors","Immediate","Cut","Rebate","Window","Links","Corners","Packing","Triple","Shift","Crowd","Sparse","Density","Walk","Strips","Variation","Chains","Support","Moment","Parametric","Band","Flow","Deviation","RecordReduction") {
        $file = Join-Path $PSScriptRoot ($name + ".lean")
        Write-Output ("Checking " + $name)
        $report = lake env lean $file
        $result = $LASTEXITCODE
        $report
        if ($result -ne 0 -or ($report -match "sorryAx|declaration uses .sorry.")) { throw ("Failed " + $name) }
    }
} finally {
    Pop-Location
}
