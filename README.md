# Epimorphisms of countable torsion-free abelian groups form a complete analytic quasi-order

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/abelian-group-epimorphisms/tree/e68a6e566f4a7dc197fc3e07cbf11906e0af8efd)

[Paper page and citation](https://ghoulrabbit.github.io/abelian-group-epimorphisms/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Version 2

For each fixed proper height type a continuous graph construction makes epimorphisms, injections and pure embeddings in the same direction equivalent. All positive instances admit epimorphisms with one common kernel up to isomorphism. The type with all heights infinite gives a Borel test.

[EpiMain.lean](lean/EpiMain.lean) gives the prescribed-type and fixed-source theorems. [EpiKernel.lean](lean/EpiKernel.lean) constructs an isomorphism with the fixed kernel. [EpiMonic.lean](lean/EpiMonic.lean) proves the two injective tests. The paper uses these results to obtain complete analytic quasi-orders and realizes branch finding as a retract of epimorphism finding. The effective retraction and Pontryagin duality are treated in the text.

第 2 版给出了固定高度类型的分类。对每个至少有一个有限高度的类型，即使要求所有非零元素的类型相同，商群关系仍是完备解析拟序。构造中，单射、纯嵌入、满射和指定核同构类型的满射同时存在或同时不存在。还可固定源群和核，让求满射等价于求树上的无限分支，且所有满射都不分裂。Lean 重编通过 25 个模块，核查了 81 处声明的公理依赖。


## Analytic completeness of epimorphism on countable abelian groups

Is the epimorphism relation a complete analytic quasi-order on the Borel space of countable abelian groups? What if both groups are torsion-free?

Yes in both cases. For countable graphs A and B, the group constructed from A surjects onto the group constructed from B exactly when A embeds as an induced subgraph of B. This answers Gao, Li, Nies and Paolini, Question 1.2. A single reduced countable torsion-free abelian group with no infinite cyclic quotient has an analytic-complete set of torsion-free quotients. Pontryagin duality gives completeness of topological group embeddability for compact connected metrizable abelian groups.

[Gao, Li, Nies and Paolini, Question 1.2](https://arxiv.org/pdf/2511.06517#page=2) · [Published original question in the Bulletin of the London Mathematical Society](https://doi.org/10.1112/blms.70375) · [Louveau and Rosendal on graph embeddability](https://doi.org/10.1090/S0002-9947-05-04005-5) · [Paolini and Shelah on pure embeddings](https://doi.org/10.1007/s11425-024-2401-0)

## 可数阿贝尔群满同态关系的解析完备性

可数阿贝尔群的满同态关系是完备解析拟序吗？限制为可数无挠阿贝尔群以后，商群关系有多复杂？

答案都是完备解析。文中对 Gao、Li、Nies 和 Paolini 的问题 1.2 给出肯定解答。由图 A 构造的无挠阿贝尔群满射到由 B 构造的群，当且仅当 A 能作为诱导子图嵌入 B。甚至固定一个源群，它的无挠商群也能编码任意解析集合。如果要求源群的有理秩有限，判断满射的复杂度则降为 Borel。

**Subject areas** · Mathematical logic · Descriptive set theory · Countable abelian groups · Torsion-free abelian groups · Epimorphism relation · Borel reducibility · Complete analytic quasi-order

**Citation** · Zirun Nie, *Epimorphisms of countable torsion-free abelian groups form a complete analytic quasi-order*, preprint, version 2, 2026. [Paper page](https://ghoulrabbit.github.io/abelian-group-epimorphisms/) · [Citation file](CITATION.cff).

## Acknowledgment

I chose to pursue an explicit question in mathematical logic and asked to revisit the proof under formal verification. Astra, an AI assistant from OpenAI, developed the initial diagram argument. In this revision Astra devised the single-prime construction, the common-kernel argument and the witness maps, wrote the Lean development, ran the checks and prepared the manuscript.
