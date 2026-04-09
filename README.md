This is a Macualay2 package implementing an algorithm of [Berglund, Blasiak, and Hersh](https://doi.org/10.1016/j.jalgebra.2006.08.020), for computing the Poincaré Series of the ground field of a monomial ring.

Given an ideal $I$ in a polynomial ring $R = k[x_1,\dots,x_n]$ over a ground field $k$, the Poincaré series of $I$ is
$$P_k^{R/I}(t) = \sum_{i = 0}^\infty \text{dim}_k \text{Ext}^i(k,k) t^i$$. When $I$ is a monomial ideal, the Poincaré series is rational and, in particular, can be written as
$$P_k^{R/I}(t) = \frac{(1 + t)^n}{f(t)}$$ for some polynomial $f(t)$. The algorithm computes the denominator for any monomial ideal, both in the standard graded and multigraded setting.

A more thorough description of the package with examples can be found in Appendix A of [my dissertation](https://curate.nd.edu/articles/dataset/Multigraded_and_Symmetric_Syzygies/28786148), included in this repository.
