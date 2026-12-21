# An all-depth auxiliary-prime parity lemma

Let \(v\) be a discrete valuation with value group \(\mathbb Z\), extended by \(v(0)=+\infty\), on a field of characteristic different from two. Assume \(A,B,W,\mu,\gamma\ne0\) and
\[
 v(\gamma)=0,\qquad v(\mu)=-1,\qquad v(C_0)\ge-2,\qquad v(\eta)\ge0.
\]
Write \(w=v(W)\) and \(h=\min(w,2w)\), and suppose \(v(J),v(K),v(M),v(N)\ge h\). No nonvanishing is assumed for these four coefficients. Suppose the following equations hold:
\[
\begin{gathered}
 BT=\gamma^2 A^2,\quad AG+BY=R^2,\quad TG+AY=V^2,\\
 MR=J^2+\Phi,\quad NV=K^2+\eta\Phi+\mu W,\quad
 \Phi=\mu A(B+T)+\mu^3W^4+C_0,\\
 p'^2=BP',\quad q'^2=BQ',\quad U'V'=\mathscr H,\quad
 (A+P')U'=(A+Q')K',\quad (A-P')V'=(A-Q')K',\\
 \mathscr H=(1-\gamma)^2 A^2-2RV+GY.
\end{gathered}
\]
Then \(v(AB)\) is even.

## Terminal parity

Suppose \(v(AB)\) is odd. If \(P'\ne0\), then \(v(P'/A)=2v(p')-v(AB)\) is odd and hence nonzero; if \(P'=0\), the difference \(A^2-P'^2\) is just \(A^2\). In either case this difference is nonzero and of even valuation, by taking the strictly smaller of the two squared valuations when \(P'\ne0\). The same holds for \(Q'\). Multiplying the last two terminal equations gives
\[
 \mathscr H(A^2-P'^2)=K'^2(A^2-Q'^2).
\]
Thus \(\mathscr H\) has even valuation or is zero.

## Bounds for the matrix outputs

Put \(s=v(A)\), \(e=v(B)-s\), and \(L=s-|e|/4\). Then \(e\) is odd and \(v(T)=s-e\). Write \(r=v(R)\) and \(d=v(V)\). If \(\Delta=A^2-BT\ne0\), eliminate with
\[
 \Delta G=AR^2-BV^2,\qquad \Delta Y=AV^2-TR^2 .
\]
When at least one of \(R,V\) is nonzero, each numerator has a unique term of least valuation, because \(e\) is odd and the output powers are squares. Consequently
\[
 v(GY)=2s-2v(\Delta)+\min(4r-e,\,4d+e).
\]
This is a finite odd integer. With \(m_0=\min(r-s-e/4,\,d-s+e/4)\) and \(v(\Delta)\ge2s\), it is at most \(2s+4m_0\). If \(m_0<0\), this bound is strictly less than both \(2s\) and \(r+d\), since \(r+d\ge2s+2m_0\). The other two terms of \(\mathscr H\) have valuations at least \(2s\) and \(r+d\), respectively. Thus \(\mathscr H\) would have the odd valuation of \(GY\), a contradiction. Since the valuations are integers or infinite and \(e\) is odd, \(m_0=0\) is impossible. We obtain \(r>s+e/4\), \(d>s-e/4\), and in particular \(r,d>L\).

If \(R=V=0\) the last bounds are automatic. If \(\Delta=0\), the second matrix row is \(A/B\) times the first, so \(V^2=(A/B)R^2\). The multiplier has odd valuation, which forces \(R=V=0\). This handles the singular matrix as well; the alternate carrier actually uses \(\Delta\ne0\). Both comparison left sides have valuation strictly greater than \(h+L\) in every case.

## The three comparison cases

The contact term has valuation \(t=2s-|e|-1=2L-|e|/2-1\), since the two valuations in \(B+T\) differ. It is an even integer and \(t<2L\).

1. If \(w<0\), then \(h=2w\) and \(v(\mu^3 W^4)=2h-3\le-7\). The minimum of \(t\) and \(2h-3\) is attained at exactly one of these terms, since their parities differ. This minimum is below the valuations of \(J^2\) and \(C_0\), and below \(2\min(h,L)\le h+L\). The first comparison is impossible.
2. If \(w\ge0\) and \(L\le-1\), then \(t<2L\le-2\). Since \(t\) is even, it is at most \(-4\), below the valuations of \(J^2,C_0,\mu^3W^4\). Also \(t<2L\le h+L\). The first comparison is again impossible.
3. If \(w\ge0\) and \(L>-1\), subtract \(\eta\) times the first comparison from the second. The left side still has valuation strictly greater than \(h+L\) since \(v(\eta)\ge0\). On the right, \(\mu W\) has exact valuation \(w-1<\min(2h,h+L)\) with \(h=w\). It is the unique term of smallest valuation, so the right side has valuation \(w-1\), a contradiction.

All cases are exhausted. The conclusion excludes odd valuation at arbitrary depth without dividing by a comparison coefficient or assuming the diagonal matrix entries form a unit determinant. The result is local and conditional on the explicit coefficient-valuation bounds in the statement.
