# The absolute infinitesimal, global Kato and Lieb classes

The [trimer proof](fractional-trimer.md) excludes the absolute infinitesimal class. Here we derive the two inclusions giving the other exclusions.

## Form normalization

In three dimensions take the absolute infinitesimal bound to mean that for every $`\epsilon>0`$ there is $`C_\epsilon`$ with

```math
 \int |v||f|^2\le \epsilon\|\nabla f\|_2^2+C_\epsilon\|f\|_2^2
 \qquad (f\in H^1(\mathbb R^3;\mathbb C)).
```

The integral is finite for each such $`f`$. This is the convention used by the Lean `InInfinitesimalClass`. If the right-hand kinetic expression is instead $`\tfrac12\|\nabla f\|_2^2`$, apply the estimate with $`\epsilon/2`$. The class requires control of $`|v|`$.

### The closable-class input to the trimer argument

An absolute infinitesimal bound also places the potential in the closable
class used for uniqueness. A smooth cutoff equal to one on a compact set
gives local integrability of the absolute value. Apply the bound with
epsilon less than one-half. After a sufficiently large scalar shift, the
kinetic-plus-potential form norm is equivalent to the Sobolev H¹ norm by the
upper and lower bounds on the potential integral. Density of compact smooth
tests in H¹ gives semiboundedness and the closed realization used in the
comparison. This permits applying the equal-density matrix comparison of
[the real-mean inverse](fractional-mean.md#uniqueness-without-assuming-finite-kinetic-energy) to an assumed one-body C₁ representative in the [trimer obstruction](fractional-trimer.md). It is formalized by
`InInfinitesimalClass.inClosableClass_complex` in
`TrimerInfinitesimalClosable.lean`.

### Lieb inclusion

Write $`v=w+z`$ almost everywhere with $`w\in L^{3/2}`$ and $`z\in L^\infty`$. For $`M>0`$ set $`t=w\mathbf 1_{\{|w|>M\}}`$. Then $`|v|\le |t|+M+\|z\|_\infty`$ and $`\|t\|_{3/2}\to0`$ by integrability of $`|w|^{3/2}`$. Hölder and the three-dimensional Sobolev inequality give

```math
 \int |v||f|^2
 \le \|t\|_{3/2}\|f\|_6^2+(M+\|z\|_\infty)\|f\|_2^2
 \le S\|t\|_{3/2}\|\nabla f\|_2^2+(M+\|z\|_\infty)\|f\|_2^2 .
```

Choose $`M`$ so $`S\|t\|_{3/2}\le\epsilon`$. This proves the bound and finiteness on the stated Sobolev domain. For complex functions the same Sobolev inequality follows by applying the real estimate to $`|f|`$ and using $`|\nabla|f||\le|\nabla f|`$ almost everywhere.

### Global Kato inclusion

Let $`W=|v|`$ and $`K(\delta)=\sup_x \int_{|x-y|<\delta}W(y)/|x-y|\,dy`$. The global Kato hypothesis is $`K(\delta)\to0`$ as $`\delta\downarrow0`$. Choose a small $`\delta_0`$ with $`K(\delta_0)<\infty`$. Each ball of radius $`\delta_0`$ has $`W`$-mass at most $`\delta_0 K(\delta_0)`$. In particular $`W`$ is locally integrable. Denote the normalized free screened Green kernel by

```math
 G_k(x,y)=\frac{e^{-k|x-y|}}{4\pi|x-y|},\qquad
 s_k=\sup_x\int G_k(x,y)W(y)\,dy .
```

For a fixed $`\delta>0`$ the inner part of this row integral is at most $`K(\delta)/(4\pi)`$. Cover each unit-width annulus $`\delta+j\le |x-y|<\delta+j+1`$ by at most $`C_{\delta,\delta_0}(j+2)^3`$ balls of radius $`\delta_0`$. The resulting outer bound for $`k\ge1`$ is at most a constant depending on $`\delta,\delta_0`$ times $`e^{-k\delta}\sum_{j\ge0}(j+2)^3e^{-j}`$. First choose $`\delta`$ small and then let $`k\to\infty`$. This proves $`s_k\to0`$ uniformly in the centers.

For bounded truncations $`W_m=\min(W,m)`$, let $`A_k=-\Delta+k^2`$. The kernel $`G_k`$ is that of $`A_k^{-1}`$. Symmetry and the row bound give, by Schur's test on $`L^2(W_m\,dx)`$, operator norm at most $`s_k`$. Equivalently,

```math
 \|W_m^{1/2}A_k^{-1}W_m^{1/2}\|_{2\to2}\le s_k,
 \qquad
 \|W_m^{1/2}A_k^{-1/2}\|_{2\to2}^2\le s_k .
```

The first inequality uses the isometry from $`L^2(W_m\,dx)`$ to functions supported on $`\{W_m>0\}`$ in ordinary $`L^2`$, given by multiplication by $`W_m^{1/2}`$. The second follows by taking the product of the operator with its adjoint. Applying it to $`A_k^{1/2}f`$ gives

```math
 \int W_m |f|^2\le s_k\bigl(\|\nabla f\|_2^2+k^2\|f\|_2^2\bigr).
```

Monotone convergence in $`m`$ gives this estimate for $`W`$. Choose $`k`$ so $`s_k\le\epsilon`$ and take $`C_\epsilon=s_k k^2`$. The factor $`1/(4\pi)`$ belongs to $`(-\Delta+k^2)^{-1}`$ in dimension three. Lean writes the screened row integral without that factor and tracks it in free-form duality.

The class exclusions apply to the selected fixed pair of actual ground states and all small positive mixture weights in the theorem. They concern a ground spatial one-body density matrix at trace $`3-t`$, not a claim about arbitrary fractional densities or a separate Fock exclusion theorem.
