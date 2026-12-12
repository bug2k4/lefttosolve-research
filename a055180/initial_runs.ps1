[CmdletBinding()]
param(
    [ValidateRange(1,100000)][int]$Steps = 1600,
    [ValidateRange(1,14400)][int]$Seconds = 120,
    [ValidateRange(1,100000)][int]$Stride = 1000
)
$ErrorActionPreference = 'Stop'
if (-not ('InitialRuns' -as [type])) {
    Add-Type -Path (Join-Path $PSScriptRoot 'InitialRuns.cs') -CompilerOptions '/optimize+'
}
foreach ($line in [InitialRuns]::Measure($Steps, $Seconds, $Stride)) {
    $line
}
