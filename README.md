# A 69-vertex bound for flat binary graph geometries

**Nataliya Polikarpova** · Faculty of Physics, M.V. Lomonosov Moscow State University · [ORCID](https://orcid.org/0009-0001-4898-207X)

[Article (PDF)](Article.pdf) · [LaTeX](Article.tex) · [Lean sources and verification logs (ZIP)](Lean69.zip) · [Work log](log.md) · [Russian mathematical notes](Proof69-RU.md)

## Result

Every connected simple undirected graph of odd order greater than three satisfying the two tests of [Physics Commons PC-90318](https://openrsi.foundation/openrsi-physics/commons/p/PC-090318/) has **at least 69 vertices**. This excludes order 67 beyond the [67-vertex bound of Zhang and Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/3368). It leaves existence at larger odd orders open.

[Order69.lean](Order69.lean) proves `PC90318.Graph.orderAtLeast69` from the [graph tests](PC90318.lean) and [connectivity](GraphSteps.lean). The geometric interpretation uses [Majid, Theorem 4.1 and Lemma 4.2](https://arxiv.org/abs/2611.39915) and the [problem formulation](https://github.com/OpenRSI-Foundation/physics-commons/issues/3002). Earlier bounds include [53](https://github.com/OpenRSI-Foundation/physics-commons/issues/3122) and [63](https://github.com/OpenRSI-Foundation/physics-commons/issues/3250). The paper gives the references and exact scope.

## Proof map

- [Residual67](Residual67.lean) reduces orders at most 67 to three configurations at degree 16.
- [Joint67](Joint67.lean) excludes two singletons by bounding the dimension of a space of products.
- [SixTypes](SixTypes.lean), [PackTest](PackTest.lean) and [SixLoads](SixLoads.lean) connect the graph to a kernel-checked enumeration of six-bit masks and its incidence consequences.
- [Independent67](Independent67.lean) treats an independent neighbourhood by changing the second endpoint and separating distant vertices with two binary coordinates.
- [Audit69](Audit69.lean) checks the transitive axiom set and key dependencies of the theorem.

## Reproduction

Use Lean 4.19.0 with its standard library. In the repository root or a fresh directory containing the extracted Lean69.zip run one command.

```sh
sh Check.sh
```

On Windows use PowerShell in the same directory.

```powershell
./Check.ps1
```

The scripts build all 110 modules in dependency order. The finite certificates may take substantial time. The expected axiom set is `propext`, `Classical.choice`, `Quot.sound`. The [final run log](check_output.txt) is an incremental verification with 87 previously built dependencies and 23 newly compiled modules. The archive includes earlier logs and a separate checksum manifest. It contains no precompiled Lean objects. See [log.md](log.md) for details.

Optional cross-check with Python 3.10 or later, with assertions enabled, and paper build with Tectonic.

```sh
python check_six.py
tectonic Article.tex
```

No official checking program is provided for PC-90318. Python is independent of the Lean proof. OpenAI Codex (GPT-6) developed the mathematical arguments, implemented the formalization and prepared the manuscript.
