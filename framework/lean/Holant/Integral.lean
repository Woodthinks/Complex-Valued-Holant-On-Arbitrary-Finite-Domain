import Holant.Coordinates
import Holant.Reconstruction

/-!
# Integral reconstruction for the incidence model

Choose one order and a single integer denominator for the full alphabet.
This includes the equality label used for bare loops. The constants bounding
entry size and multiplication depend only on the chosen alphabet model.
The final theorems turn correct modular contractions into the complex partition
function and identify the corresponding rational output.
-/

set_option autoImplicit false

noncomputable section

namespace Holant.Integral

open Reconstruction

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

/-- Evaluation at the chosen algebraic integer. -/
def specialize (α : ℂ) : AdjoinRoot (minpoly ℤ α) →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℤ ℂ) α (minpoly.aeval ℤ α)

theorem specialize_root (α : ℂ) :
    specialize α (AdjoinRoot.root (minpoly ℤ α)) = α := AdjoinRoot.lift_root _

/-- Data fixed before any instance is supplied. -/
structure Model (F : Alphabet D) where
  α : ℂ
  integral : IsIntegral ℤ α
  denom : ℤ
  denom_ne : denom ≠ 0
  table : (i : F.Label) → (Fin (F.degree i) → D) → AdjoinRoot (minpoly ℤ α)
  scale : ∀ i x, specialize α (table i x) = (denom : ℂ) * F.table i x

/-- Use the same scaled table for every occurrence, including equality. -/
theorem model_exists (F : Alphabet D) : Nonempty (Model F) := by
  obtain ⟨α, hα, a, ha, c, hc⟩ := Coordinates.integral_model F
  let t : (i : F.Label) → (Fin (F.degree i) → D) → AdjoinRoot (minpoly ℤ α)
    | none, x => if x (0 : Fin 2) = x (1 : Fin 2) then a else 0
    | some i, x => ∑ j, (c ⟨i,x⟩ j : AdjoinRoot (minpoly ℤ α)) *
        (AdjoinRoot.root (minpoly ℤ α)) ^ (j : ℕ)
  refine ⟨α, hα, a, ha, t, ?_⟩
  intro i x
  cases i with
  | none =>
    change specialize α (if x (0 : Fin 2) = x (1 : Fin 2) then a else 0) =
      a * (if x (0 : Fin 2) = x (1 : Fin 2) then (1 : ℂ) else 0)
    split <;> simp
  | some i =>
    change specialize α (∑ j, (c ⟨i,x⟩ j : AdjoinRoot (minpoly ℤ α)) *
      (AdjoinRoot.root (minpoly ℤ α)) ^ (j : ℕ)) = a * F.entry i x
    simpa only [map_sum, map_mul, map_intCast, map_pow, specialize_root] using
      (hc ⟨i,x⟩).symm

def model (F : Alphabet D) : Model F := Classical.choice (model_exists F)

namespace Model

variable (T : Model F)

abbrev poly := minpoly ℤ T.α

omit [Fintype D] in
theorem monic : T.poly.Monic := minpoly.monic T.integral

omit [Fintype D] in
theorem irreducible : Irreducible T.poly := minpoly.irreducible T.integral

omit [Fintype D] in
theorem degree_pos : 0 < T.poly.natDegree := minpoly.natDegree_pos T.integral

abbrev Index := Fin T.poly.natDegree

abbrev basis := AdjoinRoot.powerBasisAux' T.monic

/-- Bound the coefficients of every basis product. -/
def mulBound : ℕ := Finset.univ.sup fun u : T.Index × T.Index =>
  (weight T.basis (T.basis u.1 * T.basis u.2)).toNat

/-- Bound every possible table entry, including edge equalities. -/
def entryBound : ℕ := Finset.univ.sup fun u : (Σ i : F.Label, Fin (F.degree i) → D) =>
  (weight T.basis (T.table u.1 u.2)).toNat

private theorem le_bound {I : Type} [Fintype I] (f : I → ℤ) (i : I) :
    f i ≤ ((Finset.univ.sup fun j => (f j).toNat : ℕ) : ℤ) := by
  have h := Finset.le_sup (f := fun j => (f j).toNat) (Finset.mem_univ i)
  omega

omit [Fintype D] in
theorem mul_le (i j : T.Index) : weight T.basis (T.basis i * T.basis j) ≤ T.mulBound :=
  le_bound (fun u : T.Index × T.Index => weight T.basis (T.basis u.1 * T.basis u.2)) (i,j)

theorem entry_le (i : F.Label) (x : Fin (F.degree i) → D) :
    weight T.basis (T.table i x) ≤ T.entryBound :=
  le_bound (fun u : (Σ l : F.Label, Fin (F.degree l) → D) =>
    weight T.basis (T.table u.1 u.2)) ⟨i,x⟩

/-- The integral entry of a vertex in an edge assignment. -/
def localValue (G : Instance F) (u : Fin G.edges → D) (v : Fin G.vertices) :
    AdjoinRoot T.poly :=
  T.table (G.graph.label v) (G.graph.port u Empty.elim v)

theorem scaled_partition (G : Instance F) :
    specialize T.α (∑ u, ∏ v, T.localValue G u v) / (T.denom : ℂ)^G.vertices = partition G := by
  have h := clear_denominator (specialize T.α) T.denom (Int.cast_ne_zero.mpr T.denom_ne)
    (T.localValue G) (fun u v => F.table (G.graph.label v) (G.graph.port u Empty.elim v))
    (fun _ _ => T.scale _ _)
  rw [Fintype.card_fin] at h
  exact h

/-- The ring for the answer at the modulus p. -/
abbrev Residue (p : ℕ) := AdjoinRoot (T.poly.map (Int.castRingHom (ZMod p)))

/-- An ordinary contraction of the reduced local tables on the same graph. -/
def residue (G : Instance F) (p : ℕ) : T.Residue p :=
  G.graph.eval (fun i x =>
    AdjoinRoot.map (Int.castRingHom (ZMod p)) T.poly _ dvd_rfl (T.table i x)) Empty.elim

def bound (G : Instance F) : ℕ :=
  radius (Fintype.card D) G.edges G.vertices T.entryBound T.mulBound

def bits (G : Instance F) (B : ℕ) := (2 * T.bound G * B).log2 + 1

/-- A table of modular answers needs to be correct only on the sieve. -/
def coefficient (y : ∀ p, T.Residue p) (i : T.Index) (p : ℕ) : ℕ :=
  ((AdjoinRoot.modByMonicHom (T.monic.map (Int.castRingHom (ZMod p))) (y p)).coeff i).val

/-- Reconstruction in the order, before applying the chosen complex embedding. -/
def reconstruct (G : Instance F) (B : ℕ) (y : ∀ p, T.Residue p) : AdjoinRoot T.poly :=
  ∑ i, centered (goodPrimes (T.bits G B) B).toList (goodPrimes_coprime _ _) (T.bound G)
    (T.coefficient y i) • T.basis i

def answer (G : Instance F) (B : ℕ) (y : ∀ p, T.Residue p) : ℂ :=
  specialize T.α (T.reconstruct G B y) / (T.denom : ℂ) ^ G.vertices

theorem reconstruct_correct (G : Instance F) (hn : 0 < G.vertices) (B : ℕ) (hB : B ≠ 0)
    (y : ∀ p, T.Residue p)
    (hy : ∀ p ∈ goodPrimes (T.bits G B) B, y p = T.residue G p) :
    T.reconstruct G B y = ∑ u, ∏ v, T.localValue G u v := by
  let : Nonempty (Fin G.vertices) := Fin.pos_iff_nonempty.mp hn
  have hm : ∀ u v, weight T.basis (T.localValue G u v) ≤ T.entryBound :=
    fun _ _ => T.entry_le _ _
  have hw := goodPrimes_wide (T.bits G B) B (T.bound G) hB Nat.lt_log2_self
  have hw' : 2 * radius (Fintype.card D) (Fintype.card (Fin G.edges)) (Fintype.card (Fin G.vertices))
      T.entryBound T.mulBound < (goodPrimes (T.bits G B) B).toList.prod := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact hw
  have hc : ∀ i : T.Index, ∀ p ∈ (goodPrimes (T.bits G B) B).toList,
      (AdjoinRoot.modByMonicHom T.monic (∑ u, ∏ v, T.localValue G u v)).coeff i ≡
      (T.coefficient y i p : ℤ) [ZMOD (p : ℤ)] := by
    intro i p hp
    unfold coefficient
    rw [hy p (Finset.mem_toList.mp hp)]
    exact modularCoeff_correct T.monic (T.localValue G) i p (goodPrimes_pos _ _ p hp)
  have h := reconstruct_monogenic T.monic (T.localValue G) T.mul_le hm
    (goodPrimes (T.bits G B) B).toList (goodPrimes_coprime _ _) (goodPrimes_pos _ _) hw'
    (T.coefficient y) hc
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Any correct evaluator of the modular contractions suffices. -/
theorem answer_correct (G : Instance F) (hn : 0 < G.vertices) (B : ℕ) (hB : B ≠ 0)
    (y : ∀ p, T.Residue p)
    (hy : ∀ p ∈ goodPrimes (T.bits G B) B, y p = T.residue G p) :
    T.answer G B y = partition G := by
  unfold answer
  rw [T.reconstruct_correct G hn B hB y hy]
  exact T.scaled_partition G

/-- One fixed rational matrix converts the reconstructed integer coefficient
vector to the output basis. Its existence follows by extending the rational
coordinate functionals to the ambient complex vector space. On actual
partition values every such extension gives the same output. -/
theorem rational_conversion :
    ∃ A : T.Index → Fin (Coordinates.dim F) → ℚ,
      ∀ (G : Instance F), 0 < G.vertices → ∀ (B : ℕ), B ≠ 0 →
      ∀ (y : ∀ p, T.Residue p),
        (∀ p ∈ goodPrimes (T.bits G B) B, y p = T.residue G p) →
        (((T.denom ^ G.vertices : ℤ) : ℚ)⁻¹ •
          ∑ i, centered (goodPrimes (T.bits G B) B).toList
            (goodPrimes_coprime _ _) (T.bound G) (T.coefficient y i) • A i) =
            Coordinates.output G := by
  let e := (Coordinates.subfield F).val.toLinearMap
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective e
    (LinearMap.ker_eq_bot.mpr (Coordinates.subfield F).val.injective)
  let L := (Coordinates.basis F).equivFun.toLinearMap.comp r
  have hl (G : Instance F) : L (partition G) = Coordinates.output G := by
    have h : r (partition G) = Coordinates.value G := by
      change (r.comp e) (Coordinates.value G) = _
      rw [hr, LinearMap.id_apply]
    change (Coordinates.basis F).equivFun (r (partition G)) = _
    rw [h]
    rfl
  refine ⟨fun i => L (specialize T.α (T.basis i)), ?_⟩
  intro G hn B hB y hy
  have hs : T.answer G B y = (((T.denom ^ G.vertices : ℤ) : ℚ)⁻¹ •
      specialize T.α (T.reconstruct G B y)) := by
    rw [answer, Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_pow,
      div_eq_inv_mul]
  rw [← hl G, ← T.answer_correct G hn B hB y hy, hs, L.map_smul]
  unfold reconstruct
  simp only [map_sum, map_zsmul]

end Model

/-- Exact recovery on the original alphabet. Taking B = 1 uses every
prime in the range. A multiple of specified exceptional primes removes them. -/
theorem recover_partition (G : Instance F) (hn : 0 < G.vertices) (B : ℕ) (hB : B ≠ 0) :
    (model F).answer G B ((model F).residue G) = partition G :=
  (model F).answer_correct G hn B hB _ fun _ _ => rfl

theorem recover_output (G : Instance F) (hn : 0 < G.vertices) (B : ℕ) (hB : B ≠ 0)
    (q : Fin (Coordinates.dim F) → ℚ) :
    Coordinates.decode F q = (model F).answer G B ((model F).residue G) ↔
      q = Coordinates.output G := by
  rw [recover_partition G hn B hB, Coordinates.decode_eq_iff]

/-- A diagram without vertices has no edges, by the incidence bijection. -/
theorem empty_partition (G : Instance F) (hn : G.vertices = 0) : partition G = 1 := by
  let : IsEmpty (Fin G.vertices) := Fin.isEmpty_iff.mpr hn
  have he : G.edges = 0 := by
    have h := G.graph.handshake
    simpa using h
  let : IsEmpty (Fin G.edges) := Fin.isEmpty_iff.mpr he
  simp [partition, Diagram.eval, Wiring.eval, Wiring.term]

/-- The graph-independent choice of a model works also for the empty input. -/
theorem recover_all (G : Instance F) (B : ℕ) (hB : B ≠ 0) :
    (if G.vertices = 0 then 1 else (model F).answer G B ((model F).residue G)) = partition G := by
  split
  · exact (empty_partition G ‹_›).symm
  · exact recover_partition G (Nat.pos_of_ne_zero ‹_›) B hB

end Holant.Integral

end
