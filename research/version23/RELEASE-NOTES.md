# Version 23 · An explicit quartic in 138 variables

Theorem V23.10.1 gives a quartic whose rational zeros project onto exactly the integers. Its 138 variables include the input. The 116 quadratic residuals are printed in V23.9. Their sum of squares has 2,252 nonzero monomials, content one and a largest absolute coefficient of 413 bits. The [plain decimal expression](construction/inputs/expanded138.txt) is 53,652 bytes, with no whitespace or final newline.

Jose Brox with ChatGPT led this construction. Gemini 4 Carbon contributed the direct 141-variable compilation and reciprocal reduction. The Diophantine variable-bounds chat supplied the linear reduction and depth tags. The edition uses the [merged member](https://github.com/elliotglazer/diophantine-z-q/pull/182) with `C = 193^10`.

The [complete manuscript](../../manuscripts/quartic_v23.pdf) proves the split-contact bound and the simultaneous rational-point assertion used to construct witnesses. The latter follows Bhargava and Burungale's ideas and uses published results of Tian, Yuan and Zhang and the Rédei matrix formula in Stevenhagen. This edition also supplies that proof for the retained 175-variable result. The original Version 22 files keep their preprint qualification. The Châtelet application uses Colliot-Thélène, Sansuc and Swinnerton-Dyer, Part II, Theorem 8.11(b) and (d).

[Proof map](DEPENDENCIES.md) · [Source audit](ARITHMETIC-AUDIT.md) · [Reproduction](README.md) · [Preparation manifest](RELEASE-MANIFEST.json)

## Known corrections

No class A or B correction against this edition was identified at preparation. The [corrections ledger](CORRECTIONS.md) records how the preceding notes were handled. The [public backlog](https://github.com/elliotglazer/diophantine-z-q/issues/129) tracks further nonblocking notes.

## Publication record

These are the proposed release notes. The [published release](https://github.com/elliotglazer/diophantine-z-q/releases) records the exact head and merge, independent review coverage and limits, decisions on findings, release approval and downloadable asset digests.
