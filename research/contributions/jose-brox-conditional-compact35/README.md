# Smaller coefficient representation of the alternate 35-variable quartic

This note proves an algebraic compression of the alternate Center 35 system. It keeps **35 variables and 25 quadratic rows**, preserves the rational projection onto the distinguished coordinate `X`, and improves the support and coefficient-height bounds. The compression is an identity for all positive integers `ell,q`. Its application to a definition of the integers is conditional: it assumes the original system has that projection at the chosen specialization.

## Source and statement

Use the alternate carrier in the [pinned source](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/f744192c8497255a6a7f31808a253ae886bba063/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md), with its stated arithmetic and height hypotheses, not a modified local or unscaled carrier. The original source includes the [compiler](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/f744192c8497255a6a7f31808a253ae886bba063/papers/conditional_few_variables/alternate_carrier_20261213/compile_alternate.py). In that application, ell is the large prime and q is the product of auxiliary primes. For the algebra below they can be any positive integers. Put M=ell*q. Use the same shifts (1,3,7), gamma=7^10/(1+120*7^10), and field Q(rho), rho^2=2, Gamma=3(7-4rho)^2, b=12-7rho. Write c_i=i+1+1/(4i) for i in {1,3,7}, b_*=7c_1c_3/(3c_7), t_*=gamma^2/b_*.

**Inherited premises for integer definition.** One needs a fixed specialization for which (1) every rational solution of the original system has integer `X`, and (2) every integer `X` has a rational lift to that system. The source argues for such a specialization using fixed-field ordinary and truncated Vojta height and exceptional-set inputs, together with the alternate carrier's elliptic-group, prime-selection, local arithmetic, and terminal lifting inputs. The effective coefficient search would additionally require the effective geometric inputs of the source. Neither those applications nor the search is asserted or audited here. None of the three numerical fixtures is a defining specialization.

Replace the old auxiliary a by M*a, the old D by D+M*a/2, the old L by L-M*a/2, and the old s,t by (s+t)/2,(s-t)/2, respectively. All other coordinates, especially X, stay fixed. These substitutions give an invertible rational linear map for every positive ell,q.

The transformed six field rows, before the final elementary row operations, are
- D^2-M^2*a^2/4-Gamma*E^2;
- E-lambda^2;
- f*g+lambda^2-4(1+Gamma)*lambda*Z;
- (f+g)^2+16*b^2*Z*(4Z-lambda);
- s^2+t^2+4D*L+4L^2;
- 2s*t-4D*L-M^2*a^2.

The last two are twice the sum and twice the difference of the negatives of the original last two field rows after substitution. Each field row is split in the basis (1,rho). The first rational residual is M*a-X^2. The two contact rows (4 times and ell times the original contact rows after substitution, respectively) are 4AP+Nm(D+M*a/2)-ell^2 and ell*B*N_7-(7/3)q*N_1*N_3, where N_i=iA+P/i+ell.

Set J=Tr(f-s), Kc=Tr(g-t), Mt=Tr(-rho(s+f)), N=Tr(-lambda-g). The two comparison rows are
M*q*(Mt*R-J^2)-Phi and M*q*(N*V-Kc^2)-2Phi-qX, where
Phi=q(A(B+T)+a^2)-b_*ell*q^2-t_*ell^3.
Indeed the old coefficient mu=1/M, Bzero=b_*q, Tzero=t_*ell^2/q, Czero=-mu*ell*(Bzero+Tzero). Multiplying each transformed comparison row by M*q gives exactly the new form. The other eight rows (reciprocal, matrix, terminal) are unchanged; in particular this does not use a new BB lifting assertion.

Index the 25 rational rows from zero, in the order of the accompanying checker. Before primitive normalization make the following sequential elementary operations:
r1 += (81/56)r2; r5 += r3; r7 -= 2r5; r8 -= 2r6.
All of these operations have determinant one. Clearing each row's constant denominators after specializing the parameters, dividing by its integer content, and summing the squares gives a quartic with exactly the original rational projection onto X. The coefficient of X^4 is one; the only other occurrence of X is linear in the second comparison, so the quartic is primitive and has exact degree four.

## Uniform size bounds

The union of the supports of the squares of the 25 transformed formal rows has at most 365 monomials in the 35 actual variables (ell,q are fixed coefficients). The checker counts this union exactly, dropping parameter exponents before taking Minkowski sums; specialization and primitive division cannot enlarge it. Clear constant rational denominators in the formal rows and let C be the sum of squares of their integer coefficient one-norms, counting ell,q as formal variables. Every coefficient monomial in ell,q is bounded by max(M^2,ell^3) for positive integer parameters: its exponent pair is componentwise at most (2,2) or (3,0). Consequently

    H_new <= C max(M^4,ell^6),
    C = 1220777796338994099378236082050341110905886680189516.

This is a rigorous parameter-dependent coefficient height bound, not a numerical bound for an unspecified defining prime. For comparison, after the original comparison row is multiplied by M^3, its a^2 coefficient is -1, so primitive integral normalization cannot scale that row by a factor less than one. Its constant term is b_*M^3+t_*ell^5*q, both summands positive. Thus the original square sum has H_old >= max(b_*^2 M^6,t_*^2 ell^10 q^2). In particular H_new/H_old <= max(C/b_*^2,C/t_*^2)/M^2. The new representation is strictly smaller in height at every sufficiently large admissible pair. An optional deterministic rule picks the smaller-height representation for any fixed defining pair. The uniform support cap concerns the new representation alone.

At the original nondefining fixture ell=307,q=1249 the support decreases 427 -> 362 and the largest coefficient bit length 279 -> 224. No claim that this fixture defines Z is made. The exact height and digests are recorded in receipt.json. The algebraic proof applies without any assumption about the distribution of admissible primes.

## Verification and scope

Run `python3 -B check_all.py` from this directory. The check uses only the Python standard library and recomputes the receipt: all 25 formal row identities, the support bound and height constant, and the degree, primitivity, coordinate occurrence, zero-input lift, coefficient heights, term counts and digests for the three illustrative parameter pairs. The check concerns the algebraic compression only, not the inherited arithmetic, height argument, or definition of the integers. This package narrows the scope of [PR #183](https://github.com/elliotglazer/diophantine-z-q/pull/183); it does not change the manuscript or the official records.
