# Optimal valuation costs for successive minima

Robin Gounder (Vaionex Corporation) and Samuel Schmidt (Vaionex Corporation and Cornell University). Correspondence to robin@vaionex.com.

[Paper](Optimal-Valuation-Costs.pdf) · [LaTeX source](Optimal-Valuation-Costs.tex) · [Release and checksums](https://github.com/Kohze/optimal-valuation-costs/releases/tag/v1.0.0)

The paper proposes valuation-sensitive bounds for successive minima, including a moving-field gap criterion. Sufficiency uses truncated Vojta. The necessity argument for the profile costs is separate. The coefficient on the discriminant in the new gap criterion is an upper bound with no claim of optimality.

## Review status

This research preprint includes an AI disclosure. The proofs and novelty claims await independent review. The supplied checks cover selected supporting calculations and local statements. They do not establish the main theorems.

## Reproduction

Build the TeX file with XeLaTeX three times for settled references. The build uses Times New Roman and newtxmath. Run the following from the repository root with Python 3.11, SymPy, NumPy, mpmath and SciPy installed. The Lean checks use Lean 4.37.1 through Elan. Omit the `--lean` flag to run the Python checks alone.

```shell
python checks/run_checks.py --lean
python reports/refinement.py
```

The JSON files contain the expected numerical outputs. The test runner works in temporary directories. The supplementary scripts, when present, check or regenerate their adjacent JSON reports.

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [LICENSE.md](LICENSE.md).
