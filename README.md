# An independence bound below seven twelfths for edge-chromatic critical graphs

**Peiwei Wu and Qian Peng** · December 10, 2026

**Cite this preprint** · [DOI 10.5281/zenodo.25060046](https://doi.org/10.5281/zenodo.25060046)

[Read the paper (PDF)](vizing_independence_below_seven_twelfths.pdf) · [LaTeX source](vizing_independence_below_seven_twelfths.tex) · [Exact verifier](verify_vizing_indep.py)

For every finite simple connected edge-$\Delta$-critical graph $G$ of order $n$ and maximum degree $\Delta\ge3$, the paper proves

$$
\alpha(G)<\frac{20371}{35001}\,n<\frac{39}{67}\,n<\frac7{12}\,n.
$$

The estimate includes graphs with vertices of degree two. If $I$ is independent, $W=V(G)\setminus I$, and $I_j$ is the set of vertices of degree $j$ in $I$, the structural bound for $\Delta\ge9$ is

$$
2(\Delta-1)|I_2|\le5|I_\Delta|+2e(G[W]).
$$

It counts two-edge paths with multiplicity. An exact finite discharging calculation covers $3\le\Delta\le319$, and an analytic argument covers every $\Delta\ge320$. The latter upper coefficient for $\alpha(G)/n$ tends to $18/31$. The unrestricted conjecture $\alpha(G)\le n/2$ remains open. Woodall's degree-dependent bound and Cao and Chen's asymptotic $1/2+o_\Delta(1)$ theorem give the earlier comparisons. [Woodall](https://doi.org/10.1002/jgt.20493) · [Cao and Chen](https://doi.org/10.1016/j.jctb.2020.07.007)

## Reproducing the calculation

From the repository root, run Python 3 with assertions enabled.

```sh
python3 verify_vizing_indep.py
```

The program uses only the Python standard library. It checks all 317 finite maximum degrees with integer and rational arithmetic. Seven use Woodall's bound, 34 use a single cutoff, 47 use individual caps, and 229 combine a single cutoff with bounds on vertices of degrees three through five. It also checks arithmetic identities and endpoint signs used in the analytic proof.

The graph tests include 61 critical examples, 511 maximum independent sets, 9,587 verified single-edge-deletion colorings, and seven noncritical controls. They include 27 graphs from the published subcubic census. [Chen and Shan's census data](https://github.com/chenle02/edge-3-critical-graphs-data/tree/master/docs/assets/data)

The paper can be built with Tectonic.

```sh
tectonic -X compile vizing_independence_below_seven_twelfths.tex
```

## Authors

- Peiwei Wu · [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)
- Qian Peng, corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)

## License

The manuscript and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code is licensed under the [MIT License](LICENSE).
