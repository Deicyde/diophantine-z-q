# Version 23

[PDF](manuscripts/quartic_v23.pdf) · [TeX](manuscripts/quartic_v23.tex) · [Polynomial](research/version23/construction/inputs/expanded138.txt) · [Published releases and review scope](https://github.com/elliotglazer/diophantine-z-q/releases)

**Theorem V23.10.1, page 40.** A rational number is an integer if and only if it extends to a rational zero of the displayed quartic. It has 138 variables including the input, 116 squared quadratic residuals, 2,252 nonzero monomials, largest absolute coefficient of 413 bits and 53,652 bytes of plain decimal text. The fixed member has `C = 193^10`.

Jose Brox with ChatGPT led the construction. Gemini 4 Carbon contributed the direct 141-variable compilation and reciprocal reduction. The Diophantine variable-bounds chat contributed the linear reduction to 138 and the depth tags. See [credits](CREDITS.md) and [source pins](research/version23/construction/INPUTS.json).

The proof retains the earlier curve, height, modularity and prime-pattern inputs. It proves the simultaneous-point assertion after Bhargava and Burungale in V23.2 and the split-contact height theorem in V23.6. The witness construction applies the Châtelet theorem in V23.8.5. The 195-variable result remains in the manuscript as a separate construction with an ineffective constant.

- [Source and consumer map](research/version23/DEPENDENCIES.md) and [source audit](research/version23/ARITHMETIC-AUDIT.md)
- [Checks and reproduction](research/version23/README.md) and [artifact inventory](research/version23/ARTIFACTS.json)
- [Preceding edition](CURRENT_VERSION22.md), [corrections](research/version23/CORRECTIONS.md) and [release manifest](research/version23/RELEASE-MANIFEST.json)

This index identifies the edition selected by the [build profile](docs/current-manuscript.json). The [latest published release](https://github.com/elliotglazer/diophantine-z-q/releases/latest) is the official record under the [release policy](docs/release-policy.md).
