# Archived — Meta-Proving Strategy Briefing: Upgrading Our Tier-1 & Tier-2 Discovery Process

> **Historical source · 24 December 2026.** This brief preserves proposals and
> examples from that date. Do not execute its assignments, pilots or tooling
> instructions. Follow the [current meta-plan](../meta-proof-plan.md#operating-summary)
> and [workflow](../proof-workflow.md). See the [archive index](README.md).

*Date: 2026-12-24.*
*Context:* Synthesizes our meta-proving strategy retrospective following the
2026-12-23/24 Wave-3 & Wave-4 sprints (57 Lean modules, 29,458 LOC, 295 axiom
guards, `0%` on `PiHexadecimalDisjunctivity`). Designed as an actionable
briefing that other agents can read directly to update the repository's
proof-solving methodology ([meta-proof-plan.md](../meta-proof-plan.md),
[AGENTS.md](../../AGENTS.md), skills, and discovery tooling).

---

## 1. The Problem We Are Trying to Solve by Going Meta

Our existing Tier-1 / Tier-2 workflow (`Tier-1 pure-math audit + 4-Gate Countermodel Filter → Tier-2 Lean formalization in parallel, with sibling git worktrees for Tier-1`) has proven **exceptionally effective** at two things:
1. **Early falsification & boundary sharpening:** Catching false conjectures before writing Lean (e.g., disproving naive Option 2a via the $b=2, g=247$ Teichmüller-resonance counterexample; proving `exp/2026-axioms` black-box axioms yield zero conditional bridges).
2. **High-velocity, rock-solid Lean 4 formalization:** Delivering 4 new kernel-checked modules (+8,077 LOC, 0 `sorry`, 0 warnings) pushing BBP normality from fixed-$S$ smooth BBP $\to$ computable infinite-prime smooth BBP $\to$ two-tier $e_p = 1$ squarefree-prime BBP.

Yet despite this productivity, **our progress on `PiHexadecimalDisjunctivity` (and `IsDisjunctive 2 (Real.log 2)` / non-$2$-automaticity of $\pi$ and $\log 2$) remains `0%`**. Going meta diagnoses **five structural limitations** in our current process that explain *why* our workflow keeps closing routes and polishing neighboring hills instead of generating a genuine breakthrough bridge:

1. **Kill-first bias inside a single prompt:** Nearly every Tier-1 prompt asked the *same* agent to both propose a bridge and apply the 4-Gate Countermodel Filter to report the first unsupported implication. When one agent plays Builder and Adversary in a single turn, **the Adversary always wins on Turn 1**. Had Levent Alpöge run a 1-turn audit on Stepanov's method over $\mathbb{Z}$, he would have written *"Route closed: integers lack differentiation/multiplicity"* and stopped.
2. **One-shot audits instead of multi-round countermodel patching:** When an idea hits $4C(n)$, $F(n)$, or Kempner $\kappa$, we record the closure and jump to another domain instead of holding the broken proof open through 2–3 rounds of *"mutate the synthetic object to kill this specific countermodel, then re-attack."*
3. **Staying exclusively inside native problem objects:** Almost all Tier-1 exploration remained inside native objects ($y_n$, $H(z)$, $K(z)$, $K_w$). By contrast, the late-2026 number-theory breakthroughs succeeded by **inventing synthetic intermediate spaces** where arithmetic constraints become geometric cost, metric width, or lattice-slope inequalities.
4. **One-way Tier-1 $\to$ Tier-2 flow (and scorecard conflation):** Tier-2 currently only formalizes finished Tier-1 theorems (never running in reverse to mechanically weaken a missing formal hypothesis). Worse, celebrating +8,077 LOC of two-sided `Stoneham/` normality theorems, axiom-guard counts (`295`), and PDF polish creates **productive displacement activity**—quietly substituting incremental local-hill wins for uncomfortable, high-failure-rate Track-$\pi$ invention.
5. **Evaluating major breakthroughs as black-box axioms from summaries:** We audited Schanuel, effective $abc$, Vojta, and ERH as black-box axioms from a 2-page secondary summary ([math-strategy-2026-proof-playbook.md](../math-strategy-2026-proof-playbook.md)) rather than dissecting the **internal proof engines** inside the actual 2026 proofs.

---

## 2. Strategies We Think Are Valuable — and Why

### 2.1 Liberating Structures' "Creative Destruction" (Stripped-Down TRIZ) as a Gate-0 Anti-Pattern Purge

**Why it is different from full TRIZ and uniquely valuable:**
Full Altshuller TRIZ is an *object-level invention toolkit*, whereas Liberating Structures' **Creative Destruction** ([liberatingstructures.com/creative-destruction](https://www.liberatingstructures.com/creative-destruction)) is a **meta-process subtraction tool**. It strips TRIZ down to one surgical 3-step inversion:
1. *List everything you could do to guarantee the **worst possible result**.*
2. *The Reckoning: be brutally honest about what we are **currently doing** that resembles that list.*
3. *Creative Destruction: **stop doing those things** to make room for genuine breakthroughs.*

**Applying Creative Destruction directly to `pi-disjunctivity` exposes four active habits we must STOP:**
- **STOP** extending the two-sided `Stoneham/` normality hill in Lean (even clean exponent improvements like Toy A1+'s $5/2 + \varepsilon$) *unless* a theorem crosses a qualitatively new barrier (such as **one-sided disjunctivity strictly past normality**). The 12-module `Stoneham/` library is already complete enough to freeze on the standalone paper track.
- **STOP** conflating **Track P (Paper/Standalone Lean)** with **Track $\pi$ (Breakthrough Discovery)**. Never count Lean LOC, axiom-guard counts, or PDF polish as progress toward `PiHexadecimalDisjunctivity`.
- **STOP** running single-turn "audit and close" Tier-1 prompts. Prohibit an ideation agent from closing its own route on Round 1; require at least 1–2 mutation/patch rounds against the killer countermodel first.
- **STOP** dismissing 2026 frameworks based on secondary summaries or black-box axiom tests; read and extract the actual internal inequality engine first.

---

### 2.2 Extracting Internal Proof Engines from the 2026 Breakthroughs (Not Black-Box Axioms)

Treating Schanuel or ERH as a black-box axiom gave zero traction. Extracting the **internal mathematical machinery** of the late-2026 breakthroughs yields two concrete engines directly aligned with our sharpest fracture points:

1. **Engine A — OpenAI's Arithmetic Tensor Geometry (ATG) & "Spectral Prices" (Family 382 Schanuel Proof):**
   - *Mechanism:* Classical algebraic tensor rank is brittle and blows up to $\infty$ under $\theta \circ \sigma_2 = 2\sigma_2 \circ \theta$. ATG instead assigns **continuous metric "spectral prices"** (normalized convex-hull mean widths / Euclidean path distances / adelic Hodge-filtration costs) to shared tensor indices across high-order Taylor jets of path integrals ($\int \frac{du}{u}$). Crucially, these geometric lower bounds **survive approximation**.
   - *Why it matters to us (Fracture B: $\log 2 \neq D(1/2)$, $\kappa - \log 2 \notin \mathbb{Z}[1/2]$):* A $2$-automatic digit sequence is a **finite bond-dimension Matrix Product State (MPS)** with wiring cost bounded by $\log r$ across every dyadic cut, while $\log 2 = \int_1^2 \frac{du}{u}$ is literally the path integral ATG operates on. Extracting ATG's exact definition of spectral prices / tripod geometry / adelic fixed-line tests whether an *approximate* wiring-cost lower bound separates path-integral jets from finite-bond-dimension MPS at $z_0 = 1/2$, bypassing $\theta \circ \sigma_2 = 2\sigma_2 \circ \theta$.
2. **Engine B — Alpöge's Synthetic Multiplicity, Averaged Bost Slope, and One-Sided Landau Reduction (RH/GRH Proof):**
   - *Mechanism:* When function-field Stepanov failed over $\mathbb{Z}$, Alpöge built **three synthetic substitutes**: inert primes in abelian CM fields (Frobenius proxy), a $\sqrt{X}$-length chain of iterated theta lifts (multiplicity proxy), and an **averaged Bost slope inequality** (degree-bound proxy), culminating in a **one-sided** Riesz-mean bound converted by a windowed Landau theorem.
   - *Why it matters to us:*
     1. **One-sided disjunctivity $\subsetneq$ two-sided normality:** Every positive theorem in `Stoneham/` proves two-sided equidistribution $|W_m(N)| = o(N)$. Disjunctivity requires only a **one-sided hitting bound** $\sum_{n<N} \phi(\{b^n x\}) > 0$ via a Beurling–Selberg minorant—needing only a constant-factor saving $|W_m(N)|/N < c < 1$, not $o(1)$!
     2. **Averaged Bost slope / arithmetic holonomy (linking Alpöge + Calegari–Dimitrov–Tang 2024–2026):** In Track II, $Y^*(z) = \frac{z}{1-2z}(H_{\log 2}(z) - K_{\mathrm{TM}}(z))$ matched $Y(z)$ at every finite prime and differed solely by one pole at $z = 1/2$, stalling only because $K_{\mathrm{TM}}$ has conformal capacity $1$ on $|z|=1$. Studying whether an averaged Bost slope / synthetic lifting pushes conformal capacity past $1$ directly attacks our cleanest non-automaticity fracture.

---

### 2.3 Full Altshuller TRIZ (Stripped of Patent Jargon) + Five Outside-Math Strategies

While classical TRIZ is not used explicitly in mainstream pure math (its 39 physical engineering parameters don't fit deductive math), its **Physical Contradiction + 4 Separation Principles** and **Principle 22 ("Blessing in Disguise")** map directly onto our exact mathematical bottlenecks:
- *Physical Contradictions we actually face:*
  - Line 1 Double Squeeze on $\log 2$: $T_N = \operatorname{ord}_{Q_N}(2)$ must be **small** ($T_N \ll L$, for AP-splitting) AND **large** ($T_N \gg Q_N^{1/2}$, for Korobov/BGK).
  - Non-automaticity tension: the operator must commute with $\theta = z\frac{d}{dz}$ AND $\sigma_2 : z \mapsto z^2$.
- *TRIZ Separation + Principle 22:* Scale separation already produced Toy A1 and Line 1 Theorem 1.6; Principle 22 already flipped tiny Carmichael $\lambda(Q_j) = Q_j^{o(1)}$ from a fatal harm into an asset. The next untested Principle-22 move is exploiting the **extreme hyper-fragility** of avoiding Wall-C orbits ($4C(n)$ and $F(n)$ lose $100\%$ of avoidance coherence when just 3–6 top-octave primes are dropped).

Five analogous **outside-math problem-solving strategies** complement this cleanly:

| Outside Strategy | Core Mechanism | Concrete Role in Our Program |
| --- | --- | --- |
| **1. Lakatosian Dialectics** *(Proofs & Refutations)* | Hold a broken proof open through *Conjecture $\to$ Counterexample $\to$ Concept-Stretching / Lemma-Incorporation*. | Enforces a **3-Role Stateful Loop** (Builder $\leftrightarrow$ Adversary $\leftrightarrow$ Patcher) banning 1-turn route closure. |
| **2. Cryptanalytic Differential & Perturbation Thinking** | Break secret-sharing-like cancellations via chosen perturbations, differentials, and linear masks rather than passive observation. | Attack $4C(n)$ / $F(n)$'s "All-or-Nothing" 3–6 prime fragility via controlled prime-perturbation / differential functionals. |
| **3. Renormalization Group (RG) & Dualities** *(Physics)* | Integrate out fast/small scales into an effective law for large scales; seek UV/IR dualities exchanging short and long sums. | Formalize smooth/rough splitting as an RG step and hunt for duality transforms on short $L = O(1)$ top-octave sums. |
| **4. Quality-Diversity / Evolutionary Search** *(MAP-Elites / FunSearch)* | Maintain a 2D archive of boundary champions across a phase diagram and mutate adjacent cells. | Pair a reusable **12-Countermodel Zoo Harness** with our 2D phase diagram $(\text{rough sparsity } \alpha,\; T_j/L)$ to systematically search for non-circular separating functionals. |
| **5. Barrier / Lyapunov Certificates & LP/SDP Duals** *(Control Theory)* | Prove an orbit cannot stay trapped in $K_w$ by searching numerically for a one-sided barrier/minorant certificate, then certifying it analytically. | Numerically optimize Beurling–Selberg / trigonometric minorants to push **one-sided disjunctivity** strictly past two-sided normality. |

---

### 2.4 Lean + AI Meta-Techniques to Borrow

From recent formal-proving architectures (`LeanConjecturer`, `AxiomProver`, DeepSeek-Prover-V2, ICML AI4Math multi-agent provers):
- **Reverse Tier-2 $\to$ Tier-1 Feedback ("Parametric Lean Skeletons"):** Occasionally write a ~50–100 LOC Lean skeleton with an explicit hypothesis parameter `H_missing → target` and mechanically weaken `H_missing` inside Lean until the typechecker pins down the **logically weakest exact lemma** (eliminating hidden uniform-constant or quantifier errors before Tier-1 searches for a proof).
- **Clean Tier-1 / Tier-2 Workspace Isolation:** Keep **1 Tier-2 Lean subagent** in the main checkout (warm `.lake/` cache) and run parallel **Tier-1 discovery subagents** in sibling `git worktree` branches (`../wt-tier1-*`), merging cleanly with zero conflicts and committing/pushing at small-to-medium milestones.

---

## 3. Concrete Plan for Updating Our Proof-Solving Methodology

To ensure future agents actually **execute** these upgrades rather than ignoring long prose, operationalize them into **four tight, hot-path artifacts** plus **three bounded pilot sprints**:

### Phase 1 — Operationalize into the Agent Hot Path (4 Deliverables)

1. **Create `skills/pi-creative-discovery/SKILL.md` (~60 lines, installed into `.agents/skills/`):**
   A crisp imperative sister skill to [pi-argument-critic/SKILL.md](../../skills/pi-argument-critic/SKILL.md), auto-activated on Tier-1 discovery and stuckness checkpoints:
   - **Gate 0 (Creative Destruction — 60s Stop-Doing Check):** Explicitly label **Track P** vs. **Track $\pi$**; list what would guarantee `0%` on $\pi$ while looking busy; abort or pivot if the proposed cycle matches the Stop-Doing list.
   - **Step 1 (Name the Physical Contradiction):** Write the exact conflicting requirements before searching.
   - **Step 2 (3-Role Lakatosian Loop):** Spawn **Builder** (cannot declare closure on Round 1; pulls from the Contradiction Catalog or primary papers) $\to$ **Adversary** (`pi-argument-critic` + `tools/countermodel_bench.py`) $\to$ **Patcher** (mandatory 1–2 mutation rounds via Separation / Principle 22 before closure is permitted).
   - **Step 3 (Workspace & Reverse-Lean Rules):** Sibling `git worktree` branches for Tier-1; warm main checkout for Tier-2; optional ~50-LOC parametric Lean skeletons to sharpen missing hypotheses.
2. **Update [docs/meta-proof-plan.md](../meta-proof-plan.md) + Add a 3-Line Trigger in [AGENTS.md](../../AGENTS.md):**
   - Extend the existing `TRIZ for generating and improving approaches` section in [meta-proof-plan.md](../meta-proof-plan.md) with the **Creative Destruction Stop-Doing Gate**, **3-Role Builder/Adversary/Patcher separation**, **Mechanism Extraction over Black-Box Axioms**, and **Track P vs. Track $\pi$ scorecard separation** (preserving a single authoritative meta-plan rather than creating a rival policy file).
   - Add a 3-line pointer under `Bounded proof research` in [AGENTS.md](../../AGENTS.md) so every fresh session triggers `pi-creative-discovery` automatically.
3. **Build `tools/countermodel_bench.py` (Executable 12-Countermodel Zoo Harness):**
   Package all 12 surviving countermodels (`4C(n)`, `F(n)`, `cRand`, `counterexample247`, carry-free `2E`, $\Pi_2^{-1}$, Thue–Morse, paperfolding, Rudin–Shapiro, Baum–Sweet, Kempner $\kappa$, golden Sturmian) alongside $(\pi, \log 2, e)$ behind one fast CLI/Python API (< 5s runtime, offline unit-tested in `tests/`). Eliminates repeated `/tmp` boilerplate and enables rapid LP/SDP and symbolic screening across all 4 Gates.
4. **Create `docs/contradiction-catalog.md` (1-Page Living Mechanism Catalog):**
   Maintain 4-line cards (`Contradiction → Synthetic Space/Engine → Why It Worked → Open Hook for π / log 2`) seeded with OpenAI ATG spectral prices, Alpöge averaged Bost slope + windowed Landau, Calegari–Dimitrov–Tang arithmetic holonomy, Toy A1 Carmichael inversion, and Line 1 Weyl Degree-Reduction + Twisted Korobov.

### Phase 2 — Three Bounded Pilot Sprints to Validate the Upgraded Methodology

Following [meta-proof-plan.md § Lightweight evaluation](../meta-proof-plan.md#lightweight-evaluation), test the upgraded process on three discriminating pilots (adopt, revise, or drop based on observed proof-frontier movement):

1. **Pilot 1 — Primary-Source Mechanism Extraction (ATG + Averaged Bost Slope / CDT):**
   Task a read-only Tier-1 subagent to inspect primary technical sources on OpenAI's ATG (*spectral prices* / *tripod geometry* / *adelic fixed-line*) and Alpöge / Calegari–Dimitrov–Tang (*averaged Bost slope*), outputting concrete Mechanism Cards testing whether either engine attaches to $\kappa - \log 2 \notin \mathbb{Z}[1/2]$ or $Y^*(z)$ at $z = 1/2$.
2. **Pilot 2 — 3-Role Lakatosian Loop on One-Sided Disjunctivity Past Normality:**
   Run **Builder $\to$ Adversary $\to$ Patcher** on whether Beurling–Selberg one-sided trigonometric minorants (LP/SDP-assisted) prove **disjunctivity strictly past the two-sided normality threshold** on two-tier $e_p = 1$ BBP (moving our 2D phase diagram and producing the repository's first theorem that genuinely exploits disjunctivity $\subsetneq$ normality).
3. **Pilot 3 — Cryptanalytic Perturbation / Fragility Probe via `tools/countermodel_bench.py`:**
   Use the Countermodel Zoo Harness to test whether controlled prime-perturbation / differential functionals separate $(\pi, \log 2)$ from hyper-fragile avoiding Wall-C models ($4C, F, 2E$) and altered-seed Cantor orbits (`cRand`) without circularly assuming visitation.
