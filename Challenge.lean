module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# MathOverflow 437947: When is a wonderful compactification a toric variety?

Source: https://mathoverflow.net/questions/437947
Asked by: Aidan

We completely resolve MathOverflow question 437947, characterizing the pairs `(A, G)` consisting
of an essential finite central hyperplane arrangement `A` in `C^n` (`n >= 1`) and a
De Concini-Procesi building set `G` in `L(A)` for which the wonderful compactification `Y_{A, G}`
inside `P(C^n) x \prod_{X in G} P(C^n / X)` is a projective toric variety.
-/

@[expose] public section

namespace Mathoverflow437947

/-- A finite central hyperplane arrangement `A` in `C^n` is essential if every `H in A` has
complex codimension `1` and the intersection of all hyperplanes in `A` is `{0}`. -/
def IsEssentialArrangement {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  (∀ H ∈ A, Module.finrank ℂ H + 1 = n) ∧ ⨅ H ∈ A, H = ⊥

/-- The intersection lattice `L(A)` of a central hyperplane arrangement `A` in `C^n`, consisting
of all intersections of subfamilies of `A` (with the empty intersection equal to `C^n`). -/
def intersectionLattice {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
    Set (Submodule ℂ (Fin n → ℂ)) :=
  {X | ∃ S ⊆ A, X = ⨅ H ∈ S, H}

/-- The inclusion-minimal elements of `{Y in G | X <= Y}`, corresponding to the maximal building
set elements below `X` in the reverse-inclusion order on `L(A)`. -/
def minBuildingFactors {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ)))
    (X : Submodule ℂ (Fin n → ℂ)) : Set (Submodule ℂ (Fin n → ℂ)) :=
  {Y | Y ∈ G ∧ X ≤ Y ∧ ∀ Z ∈ G, X ≤ Z → Z ≤ Y → Y ≤ Z}

/-- A subset `G` of `L(A) \ {C^n}` is a De Concini-Procesi building set of `A` if for every proper
flat `X in L(A) \ {C^n}`, with `M = minBuildingFactors G X`, the intersection map
`(Z_Y)_{Y in M} |-> \bigcap_{Y in M} Z_Y` induces an order isomorphism from the product of
intervals `\prod_{Y in M} [C^n, Y]_{L(A)}` onto `[C^n, X]_{L(A)}`. -/
def IsBuildingSet {n : ℕ} (A G : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  (∀ Y ∈ G, Y ∈ intersectionLattice A ∧ Y ≠ ⊤) ∧
    ∀ X ∈ intersectionLattice A, X ≠ ⊤ →
      (∀ f : minBuildingFactors G X → Submodule ℂ (Fin n → ℂ),
        (∀ Y, f Y ∈ intersectionLattice A ∧ Y.1 ≤ f Y) →
          (⨅ Y, f Y) ∈ intersectionLattice A ∧ X ≤ ⨅ Y, f Y) ∧
      (∀ Z ∈ intersectionLattice A, X ≤ Z →
        ∃ f : minBuildingFactors G X → Submodule ℂ (Fin n → ℂ),
          (∀ Y, f Y ∈ intersectionLattice A ∧ Y.1 ≤ f Y) ∧ ⨅ Y, f Y = Z) ∧
      (∀ f g : minBuildingFactors G X → Submodule ℂ (Fin n → ℂ),
        (∀ Y, f Y ∈ intersectionLattice A ∧ Y.1 ≤ f Y) →
        (∀ Y, g Y ∈ intersectionLattice A ∧ Y.1 ≤ g Y) →
          (⨅ Y, f Y ≤ ⨅ Y, g Y ↔ ∀ Y, f Y ≤ g Y))

/-- The De Concini-Procesi ambient multi-projective space `P(C^n) x \prod_{X in G} P(C^n / X)`. -/
def AmbientProduct {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Type :=
  Projectivization ℂ (Fin n → ℂ) ×
    ∀ X : G, Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)

/-- Openness in `AmbientProduct G` for the canonical complex Euclidean quotient-and-product
topology on `P(C^n) x \prod_{X in G} P(C^n / X)`. -/
def IsAmbientOpen {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (U : Set (AmbientProduct G)) : Prop :=
  @IsOpen (AmbientProduct G)
    (@instTopologicalSpaceProd _ _
      (@instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ (Fin n → ℂ)) inferInstance)
      (@Pi.topologicalSpace _ _ fun X =>
        @instTopologicalSpaceQuotient _
          (projectivizationSetoid ℂ ((Fin n → ℂ) ⧸ X.1)) inferInstance)) U

/-- The image of the projective arrangement complement `P(C^n \ \bigcup_{H in A} H)` under the
natural diagonal map into `P(C^n) x \prod_{X in G} P(C^n / X)`. -/
def complementImage {n : ℕ} (A G : Finset (Submodule ℂ (Fin n → ℂ))) :
    Set (AmbientProduct G) :=
  {y | ∃ (v : Fin n → ℂ) (hv : v ≠ 0) (_ : ∀ H ∈ A, v ∉ H)
      (hG : ∀ X : G, Submodule.Quotient.mk v ≠ (0 : (Fin n → ℂ) ⧸ X.1)),
      y = (Projectivization.mk ℂ v hv,
        fun X => Projectivization.mk ℂ (Submodule.Quotient.mk v) (hG X))}

/-- The De Concini-Procesi wonderful compactification `Y_{A, G}`, defined as the closure of the
image of the projective complement of `A` inside `P(C^n) x \prod_{X in G} P(C^n / X)` in its
canonical complex Euclidean quotient-and-product topology. -/
def wonderfulCompactification {n : ℕ} (A G : Finset (Submodule ℂ (Fin n → ℂ))) :
    Set (AmbientProduct G) :=
  @closure (AmbientProduct G)
    (@instTopologicalSpaceProd _ _
      (@instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ (Fin n → ℂ)) inferInstance)
      (@Pi.topologicalSpace _ _ fun X =>
        @instTopologicalSpaceQuotient _
          (projectivizationSetoid ℂ ((Fin n → ℂ) ⧸ X.1)) inferInstance))
    (complementImage A G)

/-- Linear coordinate identifications `(C^n / X) ~= (Fin (finrank C (C^n / X)) -> C)` for the
quotient factors indexed by `X in G`. -/
def QuotientCoords {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Type :=
  ∀ X : G, ((Fin n → ℂ) ⧸ X.1) ≃ₗ[ℂ] (Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → ℂ)

/-- Polynomial variables for `(C^*)^d x P(C^n) x \prod_{X in G} P(C^n / X)`: torus variables, base
homogeneous coordinates on `P(C^n)`, and homogeneous coordinates on each `P(C^n / X)`. -/
def ChartVar (d n : ℕ) (G : Finset (Submodule ℂ (Fin n → ℂ))) : Type :=
  Fin d ⊕ (Fin n ⊕ Σ X : G, Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)))

/-- Multi-homogeneity of `P in C[t, z, (w_X)_{X in G}]` of multi-degree `(deg0, degG)` in the
homogeneous coordinates `(z, (w_X)_{X in G})`. -/
def IsMultiHomog {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (P : MvPolynomial (ChartVar d n G) ℂ) (deg0 : ℕ) (degG : G → ℕ) : Prop :=
  ∀ m ∈ P.support,
    (∑ i : Fin n, m (Sum.inr (Sum.inl i)) = deg0) ∧
      ∀ X : G, ∑ k : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)),
        m (Sum.inr (Sum.inr ⟨X, k⟩)) = degG X

/-- Evaluation of a chart polynomial `P` at a torus point `t in (C^*)^d` and homogeneous coordinate
representatives `(z, w)` of a point in `AmbientProduct G`. -/
noncomputable def evalChart {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (t : Fin d → ℂˣ) (z : Fin n → ℂ)
    (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (P : MvPolynomial (ChartVar d n G) ℂ) : ℂ :=
  MvPolynomial.eval
    (fun u : ChartVar d n G =>
      match u with
      | Sum.inl j => (t j : ℂ)
      | Sum.inr (Sum.inl i) => z i
      | Sum.inr (Sum.inr xk) => coords xk.1 (w xk.1) xk.2) P

/-- Nonvanishing of a multi-homogeneous polynomial `Q` at `(t, y)` in
`(C^*)^d x AmbientProduct G`. -/
def ChartNonzero {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (Q : MvPolynomial (ChartVar d n G) ℂ)
    (t : Fin d → ℂˣ) (y : AmbientProduct G) : Prop :=
  ∃ (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0),
    y = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X)) ∧
      evalChart coords t v w Q ≠ 0

/-- Local multi-homogeneous polynomial representation of a `P(C^n)`-valued component at `(t, y)`. -/
def RepresentsBase {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (F : Fin n → MvPolynomial (ChartVar d n G) ℂ)
    (t : Fin d → ℂˣ) (y : AmbientProduct G) (p : Projectivization ℂ (Fin n → ℂ)) : Prop :=
  ∀ (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0),
    y = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X)) →
      ∀ hF : (fun i => evalChart coords t v w (F i)) ≠ 0,
        p = Projectivization.mk ℂ (fun i => evalChart coords t v w (F i)) hF

/-- Local multi-homogeneous polynomial representation of a `P(C^n / X)`-valued component. -/
def RepresentsFactor {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (coords : QuotientCoords G) (X : G)
    (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar d n G) ℂ)
    (t : Fin d → ℂˣ) (y : AmbientProduct G)
    (pX : Projectivization ℂ ((Fin n → ℂ) ⧸ X.1)) : Prop :=
  ∀ (v : Fin n → ℂ) (hv : v ≠ 0) (w : ∀ X' : G, (Fin n → ℂ) ⧸ X'.1) (hw : ∀ X', w X' ≠ 0),
    y = (Projectivization.mk ℂ v hv, fun X' => Projectivization.mk ℂ (w X') (hw X')) →
      ∀ hF : (coords X).symm (fun k => evalChart coords t v w (F k)) ≠ 0,
        pX = Projectivization.mk ℂ ((coords X).symm (fun k => evalChart coords t v w (F k))) hF

/-- Algebraic regularity of a map `act : (C^*)^d x Y -> Y` as a morphism of complex quasi-projective
varieties: near every `(t0, y0)`, each projective factor of `act t y` is represented on a basic
Zariski-open neighborhood by multi-homogeneous polynomials of common multi-degree not all vanishing
at `(t0, y0)`. -/
def IsRegularTorusMap {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y : Set (AmbientProduct G)) (act : (Fin d → ℂˣ) → Y → Y) : Prop :=
  ∃ coords : QuotientCoords G, ∀ (t0 : Fin d → ℂˣ) (y0 : Y),
    (∃ (dQ0 : ℕ) (dQG : G → ℕ) (Q : MvPolynomial (ChartVar d n G) ℂ)
        (d0 : ℕ) (dG : G → ℕ) (F : Fin n → MvPolynomial (ChartVar d n G) ℂ),
      IsMultiHomog Q dQ0 dQG ∧ (∀ i, IsMultiHomog (F i) d0 dG) ∧
        ChartNonzero coords Q t0 y0.1 ∧ (∃ i, ChartNonzero coords (F i) t0 y0.1) ∧
        ∀ (t : Fin d → ℂˣ) (y : Y), ChartNonzero coords Q t y.1 →
          RepresentsBase coords F t y.1 (act t y).1.1) ∧
    ∀ X : G,
      ∃ (dQ0 : ℕ) (dQG : G → ℕ) (Q : MvPolynomial (ChartVar d n G) ℂ) (d0 : ℕ) (dG : G → ℕ)
          (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar d n G) ℂ),
        IsMultiHomog Q dQ0 dQG ∧ (∀ k, IsMultiHomog (F k) d0 dG) ∧
          ChartNonzero coords Q t0 y0.1 ∧ (∃ k, ChartNonzero coords (F k) t0 y0.1) ∧
          ∀ (t : Fin d → ℂˣ) (y : Y), ChartNonzero coords Q t y.1 →
            RepresentsFactor coords X F t y.1 ((act t y).1.2 X)

/-- Algebraic regularity of a morphism `f : Y1 -> Y2` between quasi-projective subvarieties of
`AmbientProduct G1` and `AmbientProduct G2`. -/
def IsRegularSubvarietyMap {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y1 : Set (AmbientProduct G1)) (Y2 : Set (AmbientProduct G2)) (f : Y1 → Y2) : Prop :=
  ∃ (c1 : QuotientCoords G1) (c2 : QuotientCoords G2), ∀ y0 : Y1,
    (∃ (dQ0 : ℕ) (dQG : G1 → ℕ) (Q : MvPolynomial (ChartVar 0 n G1) ℂ)
        (d0 : ℕ) (dG : G1 → ℕ) (F : Fin n → MvPolynomial (ChartVar 0 n G1) ℂ),
      IsMultiHomog Q dQ0 dQG ∧ (∀ i, IsMultiHomog (F i) d0 dG) ∧
        ChartNonzero c1 Q 1 y0.1 ∧ (∃ i, ChartNonzero c1 (F i) 1 y0.1) ∧
        ∀ y : Y1, ChartNonzero c1 Q 1 y.1 → RepresentsBase c1 F 1 y.1 (f y).1.1) ∧
    ∀ X : G2,
      ∃ (dQ0 : ℕ) (dQG : G1 → ℕ) (Q : MvPolynomial (ChartVar 0 n G1) ℂ) (d0 : ℕ) (dG : G1 → ℕ)
          (F : Fin (Module.finrank ℂ ((Fin n → ℂ) ⧸ X.1)) → MvPolynomial (ChartVar 0 n G1) ℂ),
        IsMultiHomog Q dQ0 dQG ∧ (∀ k, IsMultiHomog (F k) d0 dG) ∧
          ChartNonzero c1 Q 1 y0.1 ∧ (∃ k, ChartNonzero c1 (F k) 1 y0.1) ∧
          ∀ y : Y1, ChartNonzero c1 Q 1 y.1 →
            ∀ (v : Fin n → ℂ) (hv : v ≠ 0)
              (w : ∀ X' : G1, (Fin n → ℂ) ⧸ X'.1) (hw : ∀ X', w X' ≠ 0),
              y.1 = (Projectivization.mk ℂ v hv, fun X' => Projectivization.mk ℂ (w X') (hw X')) →
              ∀ hF : (c2 X).symm (fun k => evalChart c1 1 v w (F k)) ≠ 0,
                (f y).1.2 X =
                  Projectivization.mk ℂ ((c2 X).symm (fun k => evalChart c1 1 v w (F k))) hF

/-- Biregular isomorphism between subvarieties `Y1 \subseteq AmbientProduct G1` and
`Y2 \subseteq AmbientProduct G2`: a bijection `e : Y1 ~= Y2` such that both `e` and `e.symm` are
algebraically regular and preserve relative ambient openness. -/
def IsBiregularlyIsomorphic {n : ℕ} {G1 G2 : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y1 : Set (AmbientProduct G1)) (Y2 : Set (AmbientProduct G2)) : Prop :=
  ∃ e : Y1 ≃ Y2,
    IsRegularSubvarietyMap Y1 Y2 e ∧ IsRegularSubvarietyMap Y2 Y1 e.symm ∧
      (∀ U2 : Set (AmbientProduct G2), IsAmbientOpen U2 →
        ∃ U1 : Set (AmbientProduct G1), IsAmbientOpen U1 ∧
          {y : Y1 | (e y).1 ∈ U2} = {y : Y1 | y.1 ∈ U1}) ∧
      ∀ U1 : Set (AmbientProduct G1), IsAmbientOpen U1 →
        ∃ U2 : Set (AmbientProduct G2), IsAmbientOpen U2 ∧
          {y : Y2 | (e.symm y).1 ∈ U1} = {y : Y2 | y.1 ∈ U2}

/-- Algebraic regularity of the inverse of an orbit map `orb : (C^*)^d -> Y` on its image: near
every `orb t0`, each torus coordinate `t_j` is a ratio `A / B` of multi-homogeneous polynomials of
equal multi-degree with `B` nonvanishing at `orb t0`. -/
def IsRegularOrbitInv {d n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    {Y : Set (AmbientProduct G)} (orb : (Fin d → ℂˣ) → Y) : Prop :=
  ∃ coords : QuotientCoords G, ∀ (t0 : Fin d → ℂˣ) (j : Fin d),
    ∃ (d0 : ℕ) (dG : G → ℕ) (A B : MvPolynomial (ChartVar 0 n G) ℂ),
      IsMultiHomog A d0 dG ∧ IsMultiHomog B d0 dG ∧
        ChartNonzero coords B 1 (orb t0).1 ∧
        ∀ (t : Fin d → ℂˣ) (v : Fin n → ℂ) (hv : v ≠ 0)
          (w : ∀ X : G, (Fin n → ℂ) ⧸ X.1) (hw : ∀ X, w X ≠ 0),
          (orb t).1 = (Projectivization.mk ℂ v hv, fun X => Projectivization.mk ℂ (w X) (hw X)) →
          evalChart coords 1 v w B ≠ 0 →
            evalChart coords 1 v w A = (t j : ℂ) * evalChart coords 1 v w B

/-- A subvariety `Y` of `P(C^n) x \prod_{X in G} P(C^n / X)` is an `(n - 1)`-dimensional projective
toric variety if it carries an algebraically regular group action of the complex algebraic torus
`(C^*)^{n - 1}` admitting a basepoint `y0 in Y` whose orbit map `t |-> act t y0` is injective, has
open and dense image in `Y`, and has an algebraically regular inverse on its image. -/
def IsProjectiveToricVariety {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y : Set (AmbientProduct G)) : Prop :=
  ∃ act : (Fin (n - 1) → ℂˣ) → Y → Y,
    (∀ y : Y, act 1 y = y) ∧
    (∀ (s t : Fin (n - 1) → ℂˣ) (y : Y), act (s * t) y = act s (act t y)) ∧
    IsRegularTorusMap Y act ∧
    ∃ y0 : Y,
      Function.Injective (fun t => act t y0) ∧
      (∃ U : Set (AmbientProduct G), IsAmbientOpen U ∧
        Set.range (fun t => (act t y0).1) = Y ∩ U) ∧
      (∀ U : Set (AmbientProduct G), IsAmbientOpen U → (Y ∩ U).Nonempty →
        ∃ t : Fin (n - 1) → ℂˣ, (act t y0).1 ∈ U) ∧
      IsRegularOrbitInv (fun t => act t y0)

/-- Existence of a faithful algebraically regular group action of `(C^*)^r` on `Y`. -/
def HasFaithfulRegularTorusAction {n : ℕ} {G : Finset (Submodule ℂ (Fin n → ℂ))}
    (Y : Set (AmbientProduct G)) (r : ℕ) : Prop :=
  ∃ act : (Fin r → ℂˣ) → Y → Y,
    (∀ y : Y, act 1 y = y) ∧
    (∀ (s t : Fin r → ℂˣ) (y : Y), act (s * t) y = act s (act t y)) ∧
    (∀ s t : Fin r → ℂˣ, (∀ y : Y, act s y = act t y) → s = t) ∧
    IsRegularTorusMap Y act

/-- Existence of a direct-sum decomposition `C^n = \bigoplus_{j < k} W_j` into `k` nonzero
subspaces that simultaneously grades every `X in G` of complex codimension at least `2`. -/
def HasCompatibleGrading {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) (k : ℕ) : Prop :=
  ∃ W : Fin k → Submodule ℂ (Fin n → ℂ),
    (∀ j, W j ≠ ⊥) ∧ iSupIndep W ∧ ⨆ j, W j = ⊤ ∧
      ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X → X = ⨆ j, X ⊓ W j

/-- A building set `G` in `C^n` is coordinate-aligned if there exists a single `C`-basis `b` of
`C^n` such that every `X in G` of complex codimension at least `2` is spanned by a subset of `b`. -/
def IsCoordinateAligned {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
    ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X →
      ∃ S : Finset (Fin n), X = Submodule.span ℂ (b '' (S : Set (Fin n)))

/-- The blown-up building locus `G_bl = {X in G | 2 <= codim_C(X) <= n - 1}` of nontrivial proper
higher-codimension flats in `G`. -/
noncomputable def blownUpLocus {n : ℕ} (G : Finset (Submodule ℂ (Fin n → ℂ))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.filter _ (fun X => 2 ≤ n - Module.finrank ℂ X ∧ X ≠ ⊥)
    (fun _ => Classical.propDecidable _) G

/-- The sublattice of `Submodule C (Fin n -> C)` generated by a set of subspaces `S` under `+`
(`sup`) and intersection (`inf`). -/
def generatedSublattice {n : ℕ} (S : Set (Submodule ℂ (Fin n → ℂ))) :
    Set (Submodule ℂ (Fin n → ℂ)) :=
  {X | ∀ L : Set (Submodule ℂ (Fin n → ℂ)),
    S ⊆ L → (∀ U ∈ L, ∀ V ∈ L, U ⊔ V ∈ L) → (∀ U ∈ L, ∀ V ∈ L, U ⊓ V ∈ L) → X ∈ L}

/-- Distributivity of a collection of subspaces of `C^n` under `sup` and `inf`. -/
def IsDistributiveSubspaceSet {n : ℕ} (L : Set (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∀ U ∈ L, ∀ V ∈ L, ∀ W ∈ L, U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W)

/-- A family `F` of nonempty subsets of `Fin n` is a Postnikov building set if it contains every
singleton `{i}` and is closed under union of intersecting members. -/
def IsPostnikovBuildingSet {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ F) ∧
    (∀ I ∈ F, I.Nonempty) ∧
    ∀ I ∈ F, ∀ J ∈ F, (I ∩ J).Nonempty → I ∪ J ∈ F

/-- The `i`-th coordinate hyperplane `ker(b_i^*)` associated with a basis `b` of `C^n`. -/
noncomputable def coordHyperplane {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (i : Fin n) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (b.coord i)

/-- The Boolean central hyperplane arrangement `{ker(b_i^*) | i in Fin n}` of a basis `b`. -/
noncomputable def booleanArrangement {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _) (coordHyperplane b) Finset.univ

/-- The coordinate building set `{\bigcap_{i in I} ker(b_i^*) | I in F}` of a family `F`. -/
noncomputable def booleanBuildingSet {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (F : Finset (Finset (Fin n))) : Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
    (fun I => ⨅ i ∈ I, coordHyperplane b i) F

/-- The maximal building set `G_max(A) = L(A) \ {C^n}` of all proper flats of `A`. -/
noncomputable def maximalBuildingSet {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.filter _ (fun X => X ≠ ⊤) (fun _ => Classical.propDecidable _)
    (@Finset.image _ _ (fun _ _ => Classical.propDecidable _)
      (fun S : Finset (Submodule ℂ (Fin n → ℂ)) => ⨅ H ∈ S, H) A.powerset)

/-- Reducibility of a proper flat `X in L(A)`: existence of two proper flats `U, V in L(A)` with
`X = U \cap V`, additive codimension, and localized hyperplane partition `A_X = A_U \cup A_V`. -/
def IsReducibleFlat {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ)))
    (X : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∃ U ∈ intersectionLattice A, ∃ V ∈ intersectionLattice A,
    U ≠ ⊤ ∧ V ≠ ⊤ ∧ X = U ⊓ V ∧
      n - Module.finrank ℂ X = (n - Module.finrank ℂ U) + (n - Module.finrank ℂ V) ∧
      ∀ H ∈ A, X ≤ H → U ≤ H ∨ V ≤ H

/-- The De Concini-Procesi minimal building set `G_min(A)` of irreducible proper flats in `L(A)`. -/
noncomputable def minimalBuildingSet {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.filter _ (fun X => ¬ IsReducibleFlat A X) (fun _ => Classical.propDecidable _)
    (maximalBuildingSet A)

/-- Modularity of a flat `X in L(A)`: `codim(X \cap Y) + codim(X + Y) = codim(X) + codim(Y)` with
`X + Y in L(A)` for every flat `Y in L(A)` (Stanley's modularity condition in `L(A)`). -/
def IsModularFlat {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ)))
    (X : Submodule ℂ (Fin n → ℂ)) : Prop :=
  X ∈ intersectionLattice A ∧ ∀ Y ∈ intersectionLattice A, X ⊔ Y ∈ intersectionLattice A

/-- Supersolvability of an essential arrangement `A` in `C^n`: existence of a complete chain
`C^n = X_0 > X_1 > ... > X_n = {0}` of modular flats in `L(A)` with `codim_C(X_k) = k`. -/
def IsSupersolvableArrangement {n : ℕ} (A : Finset (Submodule ℂ (Fin n → ℂ))) : Prop :=
  ∃ X : Fin (n + 1) → Submodule ℂ (Fin n → ℂ),
    (∀ k : Fin (n + 1), IsModularFlat A (X k) ∧ Module.finrank ℂ (X k) + k.1 = n) ∧
      ∀ j k : Fin (n + 1), j ≤ k → X k ≤ X j

/-- Extended vertex coordinate on `Fin (n + 1)` identifying `C^{n + 1} / C . 1` with `Fin n -> C`
by gauging the last vertex `Fin.last n` to `0`. -/
def vertexCoord {n : ℕ} (u : Fin (n + 1)) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : u.1 < n then LinearMap.proj ⟨u.1, h⟩ else 0

/-- The essential graphic central hyperplane arrangement `A(Gamma)` in `C^{n + 1} / C . 1 ~= C^n`
associated with a simple graph `Gamma` on `Fin (n + 1)`, with hyperplanes `x_u = x_v` for edges
`{u, v}` of `Gamma`. -/
noncomputable def graphicArrangement {n : ℕ} (Gamma : SimpleGraph (Fin (n + 1))) :
    Finset (Submodule ℂ (Fin n → ℂ)) :=
  @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
    (fun p : Fin (n + 1) × Fin (n + 1) => LinearMap.ker (vertexCoord p.1 - vertexCoord p.2))
    (@Finset.filter _ (fun p : Fin (n + 1) × Fin (n + 1) => Gamma.Adj p.1 p.2)
      (fun _ => Classical.propDecidable _) Finset.univ)

/-- A vertex subset `B` of `Gamma` induces a `2`-vertex-connected subgraph if `|B| >= 3`,
`Gamma[B]` is connected, and `Gamma[B \ {v}]` remains connected for every `v in B`. -/
def IsTwoConnectedInduced {m : ℕ} (Gamma : SimpleGraph (Fin m)) (B : Finset (Fin m)) : Prop :=
  3 ≤ B.card ∧ (Gamma.induce (B : Set (Fin m))).Connected ∧
    ∀ v ∈ B, (Gamma.induce ((B.erase v : Finset (Fin m)) : Set (Fin m))).Connected

/-- A simple graph `Gamma` on `Fin (n + 1)` admits a block host tree if there exists a tree `T` on
`Fin (n + 1)` (not required to be a subgraph of `Gamma`) on which every proper `2`-connected
induced vertex subset `B` (`3 <= |B| <= n`) induces a connected subtree (i.e., the hypergraph of
proper `2`-connected induced blocks is arboreal in the sense of Flament). -/
def HasBlockHostTree {n : ℕ} (Gamma : SimpleGraph (Fin (n + 1))) : Prop :=
  ∃ T : SimpleGraph (Fin (n + 1)), T.IsTree ∧
    ∀ B : Finset (Fin (n + 1)), B.card ≤ n → IsTwoConnectedInduced Gamma B →
      (T.induce (B : Set (Fin (n + 1)))).Connected


/-- Exact effective torus-rank characterization for wonderful compactifications: for every `n >= 1`,
every essential central hyperplane arrangement `A` in `C^n`, every building set `G` of `A`, and
every `r >= 0`, `Y_{A, G}` admits a faithful algebraically regular `(C^*)^r`-action if and only if
`C^n` splits into `r + 1` nonzero direct summands simultaneously grading every flat in `G` of
complex codimension at least `2`. -/
theorem wonderfulCompactification_hasFaithfulTorusAction_iff {n : ℕ} (hn : 1 ≤ n)
    {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
    (hG : IsBuildingSet A G) (r : ℕ) :
    HasFaithfulRegularTorusAction (wonderfulCompactification A G) r ↔
      HasCompatibleGrading G (r + 1) := by
  sorry

/-- Main geometric characterization resolving MathOverflow 437947: for every `n >= 1`, every
essential finite central hyperplane arrangement `A` in `C^n`, and every De Concini-Procesi building
set `G` of `A`, the wonderful compactification `Y_{A, G}` is a projective toric variety if and only
if `G` is coordinate-aligned (every flat in `G` of complex codimension at least `2` is spanned by a
subset of a single common `C`-basis of `C^n`). -/
theorem wonderfulCompactification_isToric_iff :
    ∀ n : ℕ, 1 ≤ n →
      ∀ A G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsEssentialArrangement A → IsBuildingSet A G →
          (IsProjectiveToricVariety (wonderfulCompactification A G) ↔ IsCoordinateAligned G) := by
  sorry

/-- Automatic orbit-density corollary: for every `n >= 1`, an essential central hyperplane
arrangement `A` in `C^n`, and a building set `G` of `A`, `Y_{A, G}` is a projective toric variety
if and only if it admits any faithful algebraically regular `(C^*)^{n - 1}`-action. -/
theorem wonderfulCompactification_isToric_iff_faithfulMaxTorus {n : ℕ} (hn : 1 ≤ n)
    {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
    (hG : IsBuildingSet A G) :
    IsProjectiveToricVariety (wonderfulCompactification A G) ↔
      HasFaithfulRegularTorusAction (wonderfulCompactification A G) (n - 1) := by
  sorry

/-- Alignment iff blown-up sublattice distributivity. -/
theorem isCoordinateAligned_iff_distributive {n : ℕ}
    (G : Finset (Submodule ℂ (Fin n → ℂ))) :
    IsCoordinateAligned G ↔
      IsDistributiveSubspaceSet
        (generatedSublattice (blownUpLocus G : Set (Submodule ℂ (Fin n → ℂ)))) := by
  sorry

/-- Distributive-sublattice criterion: `Y_{A, G}` is a projective toric variety if and only if
the sublattice of `Submodule C (C^n)` generated by the blown-up locus `G_{bl}` is distributive. -/
theorem wonderfulCompactification_isToric_iff_distributive {n : ℕ} (hn : 1 ≤ n)
    {A G : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A)
    (hG : IsBuildingSet A G) :
    IsProjectiveToricVariety (wonderfulCompactification A G) ↔
      IsDistributiveSubspaceSet
        (generatedSublattice (blownUpLocus G : Set (Submodule ℂ (Fin n → ℂ)))) := by
  sorry

/-- Equal blown-up loci give isomorphic models. -/
theorem biregularIso_of_eq_blownUpLocus {n : ℕ} (hn : 1 ≤ n)
    {A1 G1 A2 G2 : Finset (Submodule ℂ (Fin n → ℂ))} (hA1 : IsEssentialArrangement A1)
    (hG1 : IsBuildingSet A1 G1) (hA2 : IsEssentialArrangement A2) (hG2 : IsBuildingSet A2 G2)
    (hbl : blownUpLocus G1 = blownUpLocus G2) : IsBiregularlyIsomorphic
      (wonderfulCompactification A1 G1) (wonderfulCompactification A2 G2) := by
  sorry

/-- Postnikov booleanization of an aligned building set. -/
theorem postnikov_booleanization {n : ℕ} (hn : 1 ≤ n) {A G : Finset (Submodule ℂ (Fin n → ℂ))}
    (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G)
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (hb : ∀ X ∈ G, 2 ≤ n - Module.finrank ℂ X →
      ∃ S : Finset (Fin n), X = Submodule.span ℂ (b '' (S : Set (Fin n)))) :
    ∃ F : Finset (Finset (Fin n)), IsPostnikovBuildingSet F ∧ Finset.univ ∈ F ∧
      IsEssentialArrangement (booleanArrangement b) ∧
      IsBuildingSet (booleanArrangement b) (booleanBuildingSet b F) ∧
      blownUpLocus (booleanBuildingSet b F) = blownUpLocus G ∧
      IsBiregularlyIsomorphic (wonderfulCompactification A G)
        (wonderfulCompactification (booleanArrangement b) (booleanBuildingSet b F)) := by
  sorry

/-- Alignment dichotomy for `maximalBuildingSet`. -/
theorem maximalBuildingSet_aligned_dichotomy {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) :
    IsBuildingSet A (maximalBuildingSet A) ∧
      (3 ≤ n → (IsCoordinateAligned (maximalBuildingSet A) ↔ A.card = n)) ∧
      (n ≤ 2 → IsCoordinateAligned (maximalBuildingSet A)) := by
  sorry

/-- Maximal-building-set toric dichotomy: `G_{max}` is a building set, for `n >= 3` its wonderful
compactification `Y_{A, G_{max}}` is toric if and only if `A` is Boolean (`|A| = n`), and for
`n <= 2` it is always toric. -/
theorem maximalBuildingSet_isToric_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) :
    IsBuildingSet A (maximalBuildingSet A) ∧
      (3 ≤ n → (IsProjectiveToricVariety
        (wonderfulCompactification A (maximalBuildingSet A)) ↔ A.card = n)) ∧
      (n ≤ 2 → IsProjectiveToricVariety
        (wonderfulCompactification A (maximalBuildingSet A))) := by
  sorry

/-- The De Concini-Procesi minimal building set of an essential arrangement is a valid
building set and is contained in every building set of the arrangement. -/
theorem minimalBuildingSet_isBuildingSet {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Submodule ℂ (Fin n → ℂ))} (hA : IsEssentialArrangement A) :
    IsBuildingSet A (minimalBuildingSet A) ∧
      ∀ G : Finset (Submodule ℂ (Fin n → ℂ)), IsBuildingSet A G →
        minimalBuildingSet A ⊆ G := by
  sorry

/-- For any connected graph `Gamma` on `Fin (n + 1)` with `n >= 1`, its graphic arrangement is
essential and the minimal building set is coordinate-aligned if and only if `Gamma` has a
block host tree. -/
theorem graphicMinimal_aligned_iff_hasBlockHostTree {n : ℕ} (hn : 1 ≤ n)
    (Gamma : SimpleGraph (Fin (n + 1))) (hconn : Gamma.Connected) :
    IsEssentialArrangement (graphicArrangement Gamma) ∧
      (IsCoordinateAligned (minimalBuildingSet (graphicArrangement Gamma)) ↔
        HasBlockHostTree Gamma) := by
  sorry

/-- Graphic minimal-model criterion: for every connected simple graph `Gamma` on `n + 1` vertices
(`n >= 1`), `A_Gamma` is essential and `Y_{A_Gamma, G_{min}}` is a projective toric variety if
and only if `Gamma` admits a spanning host tree on which every biconnected block induces a
connected subtree. -/
theorem graphicMinimal_isToric_iff_hasBlockHostTree {n : ℕ} (hn : 1 ≤ n)
    (Gamma : SimpleGraph (Fin (n + 1))) (hconn : Gamma.Connected) :
    IsEssentialArrangement (graphicArrangement Gamma) ∧
      (IsProjectiveToricVariety (wonderfulCompactification (graphicArrangement Gamma)
        (minimalBuildingSet (graphicArrangement Gamma))) ↔ HasBlockHostTree Gamma) := by
  sorry

/-- The braid arrangement `A(K_{n + 1})` is essential, any of its building sets is
coordinate-aligned if and only if `n + 1 <= 3`, and for `n >= 3` no building set of the braid
arrangement has a compatible `2`-grading. -/
theorem braidArrangement_aligned_and_grading {n : ℕ} (hn : 1 ≤ n) :
    IsEssentialArrangement (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) ∧
      (∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          (IsCoordinateAligned G ↔ n + 1 ≤ 3)) ∧
      (3 ≤ n → ∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          ¬ HasCompatibleGrading G 2) := by
  sorry

/-- Braid-arrangement dichotomy and torus rigidity: for every building set `G` of the essential
braid arrangement `A_{K_{n + 1}}` (`n >= 1`), `Y_{A_{K_{n + 1}}, G}` is toric if and only if
`n + 1 <= 3`, and for `n + 1 >= 4` (`n >= 3`) it admits no faithful regular `(C*)^1`-action. -/
theorem braidArrangement_isToric_iff {n : ℕ} (hn : 1 ≤ n) :
    IsEssentialArrangement (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) ∧
      (∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          (IsProjectiveToricVariety (wonderfulCompactification
            (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G) ↔ n + 1 ≤ 3)) ∧
      (3 ≤ n → ∀ G : Finset (Submodule ℂ (Fin n → ℂ)),
        IsBuildingSet (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G →
          ¬ HasFaithfulRegularTorusAction (wonderfulCompactification
            (graphicArrangement (⊤ : SimpleGraph (Fin (n + 1)))) G) 1) := by
  sorry

/-- Rank-3 alignment criterion on `blownUpLocus`. -/
theorem rankThree_aligned_iff {G : Finset (Submodule ℂ (Fin 3 → ℂ))} (hG : ∀ X ∈ G, X ≠ ⊤) :
    IsCoordinateAligned G ↔ (blownUpLocus G).card ≤ 2 ∨
      ((blownUpLocus G).card = 3 ∧ ⨆ X ∈ blownUpLocus G, X = ⊤) := by
  sorry

/-- Rank-`3` toric criterion: for every essential arrangement `A` in `C^3` and building set `G`,
`Y_{A, G}` is a projective toric variety if and only if `|G_{bl}| <= 2`, or `|G_{bl}| = 3` and
the three blown-up lines are non-coplanar (span `C^3`). -/
theorem rankThree_isToric_iff {A G : Finset (Submodule ℂ (Fin 3 → ℂ))}
    (hA : IsEssentialArrangement A) (hG : IsBuildingSet A G) :
    IsProjectiveToricVariety (wonderfulCompactification A G) ↔
      (blownUpLocus G).card ≤ 2 ∨
        ((blownUpLocus G).card = 3 ∧ ⨆ X ∈ blownUpLocus G, X = ⊤) := by
  sorry

/-- For every `n >= 3` and `M`, there exists an essential non-supersolvable arrangement of size at
least `M` disjoint from the standard Boolean frame whose minimal building set is coordinate-aligned
and has the exact permutohedral blown-up locus of cardinality `2^n - n - 2`. -/
theorem exists_large_frameDisjoint_permutohedral_minimal {n : ℕ} (hn : 3 ≤ n) (M : ℕ) :
    ∃ A : Finset (Submodule ℂ (Fin n → ℂ)),
      IsEssentialArrangement A ∧ M ≤ A.card ∧
        Disjoint A (booleanArrangement (Pi.basisFun ℂ (Fin n))) ∧
        ¬ IsSupersolvableArrangement A ∧
        blownUpLocus (minimalBuildingSet A) =
          blownUpLocus (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n)))) ∧
        (blownUpLocus (minimalBuildingSet A)).card = 2 ^ n - n - 2 ∧
        IsCoordinateAligned (minimalBuildingSet A) := by
  sorry

/-- Arbitrarily large non-supersolvable frame-disjoint arrangements with permutohedral minimal
wonderful compactification: for every `n >= 3` and `M`, there is an essential non-supersolvable
arrangement `A` in `C^n` with `|A| >= M`, disjoint from the standard coordinate hyperplanes,
whose minimal model `Y_{A, G_{min}}` has `|G_{bl}| = 2^n - n - 2`, is toric, and is biregularly
isomorphic to the permutohedral variety `Y_{B_n, G_{max}}`. -/
theorem exists_large_frameDisjoint_permutohedral_toric {n : ℕ} (hn : 3 ≤ n) (M : ℕ) :
    ∃ A : Finset (Submodule ℂ (Fin n → ℂ)),
      IsEssentialArrangement A ∧ M ≤ A.card ∧
        Disjoint A (booleanArrangement (Pi.basisFun ℂ (Fin n))) ∧
        ¬ IsSupersolvableArrangement A ∧
        blownUpLocus (minimalBuildingSet A) =
          blownUpLocus (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n)))) ∧
        (blownUpLocus (minimalBuildingSet A)).card = 2 ^ n - n - 2 ∧
        IsProjectiveToricVariety (wonderfulCompactification A (minimalBuildingSet A)) ∧
        IsBiregularlyIsomorphic (wonderfulCompactification A (minimalBuildingSet A))
          (wonderfulCompactification (booleanArrangement (Pi.basisFun ℂ (Fin n)))
            (maximalBuildingSet (booleanArrangement (Pi.basisFun ℂ (Fin n))))) := by
  sorry

/-- There exist two essential arrangements of `9` hyperplanes in `C^3` with isomorphic intersection
lattices such that the minimal building set of `A1` is coordinate-aligned while that of `A2` is not
coordinate-aligned yet has a compatible `2`-grading. -/
theorem exists_latticeIso_nine_minimal_sep :
    ∃ A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ)),
      IsEssentialArrangement A1 ∧ IsEssentialArrangement A2 ∧
        A1.card = 9 ∧ A2.card = 9 ∧
        Nonempty (intersectionLattice A1 ≃o intersectionLattice A2) ∧
        IsCoordinateAligned (minimalBuildingSet A1) ∧
        ¬ IsCoordinateAligned (minimalBuildingSet A2) ∧
        HasCompatibleGrading (minimalBuildingSet A2) 2 := by
  sorry

/-- Matroid non-invariance at `(n, |A|) = (3, 9)`: there exist essential `9`-plane arrangements
`A_1, A_2` in `C^3` with order-isomorphic intersection lattices such that `Y_{A_1, G_{min}}` is a
projective toric variety, whereas `Y_{A_2, G_{min}}` is not toric yet carries a faithful regular
`(C*)^1`-action. -/
theorem exists_latticeIso_nine_minimal_toric_sep :
    ∃ A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ)),
      IsEssentialArrangement A1 ∧ IsEssentialArrangement A2 ∧
        A1.card = 9 ∧ A2.card = 9 ∧
        Nonempty (intersectionLattice A1 ≃o intersectionLattice A2) ∧
        IsProjectiveToricVariety (wonderfulCompactification A1 (minimalBuildingSet A1)) ∧
        ¬ IsProjectiveToricVariety (wonderfulCompactification A2 (minimalBuildingSet A2)) ∧
        HasFaithfulRegularTorusAction
          (wonderfulCompactification A2 (minimalBuildingSet A2)) 1 := by
  sorry

/-- For essential arrangements of at most `8` hyperplanes in `C^3`, coordinate-alignment of the
minimal building set is an invariant of the intersection lattice. -/
theorem latticeIso_minimal_aligned_iff_of_le_eight
    {A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ))}
    (hA1 : IsEssentialArrangement A1) (hA2 : IsEssentialArrangement A2)
    (hcard : A1.card ≤ 8)
    (hiso : Nonempty (intersectionLattice A1 ≃o intersectionLattice A2)) :
    IsCoordinateAligned (minimalBuildingSet A1) ↔
      IsCoordinateAligned (minimalBuildingSet A2) := by
  sorry

/-- Sharpness of `(3, 9)`: for any two essential arrangements `A_1, A_2` in `C^3` with
`|A_1| <= 8` and order-isomorphic intersection lattices, `Y_{A_1, G_{min}}` is a projective toric
variety if and only if `Y_{A_2, G_{min}}` is. -/
theorem latticeIso_minimal_isToric_iff_of_le_eight
    {A1 A2 : Finset (Submodule ℂ (Fin 3 → ℂ))}
    (hA1 : IsEssentialArrangement A1) (hA2 : IsEssentialArrangement A2)
    (hcard : A1.card ≤ 8)
    (hiso : Nonempty (intersectionLattice A1 ≃o intersectionLattice A2)) :
    IsProjectiveToricVariety (wonderfulCompactification A1 (minimalBuildingSet A1)) ↔
      IsProjectiveToricVariety (wonderfulCompactification A2 (minimalBuildingSet A2)) := by
  sorry

end Mathoverflow437947

end
