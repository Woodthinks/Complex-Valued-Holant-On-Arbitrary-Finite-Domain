import Holant.QuadraticMixedLines

/-!
# Registered frames and their scalar interfaces

A frame may depend on the physical labels of a block assignment. Its
line variables are injected in a common ambient label set. The decoding
routine assigns zero to unused labels. The dual is existential proof
data and is absent from both the line and the value algorithms.
-/

set_option autoImplicit false

namespace Holant.Quadratic

namespace Mixed

attribute [local instance] portFinite portGroup portDecidable

structure Frame (L K : Type) [Field K] (d b : ℕ) where
  v : ℕ
  n : ℕ
  r : Fin v → ℕ
  p : Wiring r n
  D : Fin n → Type
  B : Fin n → Type
  [dg : ∀ e, AddCommGroup (D e)]
  [bg : ∀ e, AddCommGroup (B e)]
  [df : ∀ e, Fintype (D e)]
  [bf : ∀ e, Fintype (B e)]
  [de : ∀ e, DecidableEq (D e)]
  P : ∀ e, Characters (D e) (B e) K
  C : ∀ a, Characters (State p D a) (State p B a) K
  ket : ∀ a, State p D a → K
  compatible : Compatible p P C
  dual : ∃ w : ∀ a, State p D a → K, ∀ a,
    (∑ x, w a x * ket a x) = 1 ∧ (C a).Eigenlines (ket a) (w a) ∧ Paired (ket a) (w a)
  encode : Label D B → L
  decode : L → Option (Label D B)
  inverse : ∀ l z, decode l = some z ↔ l = encode z
  letters : ∀ e, List (D e)
  views : ∀ a, List (State p D a)
  full : ∀ e z, z ∈ letters e
  cover : ∀ a z, z ∈ views a
  hd : ∀ e, Fintype.card (D e) ≤ d
  hb : ∀ a, Fintype.card (State p D a) ≤ b
  hD : ∀ e, (Fintype.card (D e) : K) ≠ 0
  hB : ∀ e, (Fintype.card (B e) : K) ≠ 0

attribute [instance] Frame.dg Frame.bg Frame.df Frame.bf Frame.de

namespace Frame

variable {L K : Type} [Field K] {d b : ℕ} (F : Frame L K d b)

theorem chart (a : Fin F.v) : ∃ y, Chart (F.ket a) y := by
  obtain ⟨w,hw⟩ := F.dual
  obtain ⟨h1,he,_⟩ := hw a
  have hn : (∑ x, w a x * F.ket a x) ≠ 0 := h1.symm ▸ one_ne_zero
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hB : (Fintype.card (State F.p F.B a) : K) ≠ 0 := by
    rw [Fintype.card_pi,Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => F.hB _
  exact ⟨y,(F.C a).chart hB he (mul_ne_zero_iff.mp hy).1 (mul_ne_zero_iff.mp hy).2⟩

theorem injective : Function.Injective F.encode := by
  intro x y h
  exact Option.some.inj (((F.inverse (F.encode x) x).mpr rfl).symm.trans
    ((F.inverse (F.encode x) y).mpr h))

def contraction : K := Mixed.eval F.p F.ket

variable [DecidableEq K]

def compute : K :=
  value F.p F.ket F.letters F.full F.hd F.views F.cover F.hb F.chart

theorem compute_correct : F.compute = F.contraction :=
  value_correct _ _ _ _ _ _ _ _ _

def line (l : L) : K :=
  match F.decode l with
  | none => 0
  | some z => lineEntry F.p F.C F.ket F.views z

theorem line_image (z : Label F.D F.B) :
    F.line (F.encode z) = lineEntry F.p F.C F.ket F.views z := by
  simp [line,(F.inverse _ z).mpr rfl]

theorem line_detects [Fintype L] : (∑ l, F.line l) ≠ 0 ↔ F.contraction ≠ 0 := by
  obtain ⟨w,hw⟩ := F.dual
  have hh := lineEntry_detects F.p F.P F.C F.compatible F.ket w F.views F.cover
    (fun a => (hw a).1) (fun a => (hw a).2.1) F.hD F.hB F.chart (fun a => (hw a).2.2)
  have h : (∑ z, lineEntry F.p F.C F.ket F.views z) = ∑ l, F.line l := by
    refine Fintype.sum_of_injective _ F.injective _ _ ?_ (fun z => (F.line_image z).symm)
    intro l hl
    unfold line
    cases he : F.decode l with
    | none => rfl
    | some z => exact (hl ⟨z,((F.inverse _ _).mp he).symm⟩).elim
  rw [← h]
  exact hh

end Frame

section Reduction

variable {v n d b : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D B : Fin n → Type} {K L R : Type} [Field K] [CommRing R]
  [∀ e, AddCommGroup (D e)] [∀ e, AddCommGroup (B e)]
  [∀ e, Fintype (D e)] [∀ e, Fintype (B e)] [∀ e, DecidableEq (D e)]

/-- Construction from the integral ket model. -/
def Frame.reduced (ρ : R →+* K) (M : ∀ a, Model R (State p D a) (State p B a))
    (P : ∀ e, Characters (D e) (B e) K)
    (hD : ∀ e, (Fintype.card (D e) : K) ≠ 0)
    (hB : ∀ e, (Fintype.card (B e) : K) ≠ 0)
    (hB' : ∀ a, (Fintype.card (State p B a) : K) ≠ 0)
    (hc : Compatible p P (fun a => (M a).reduced ρ (hB' a)))
    (encode : Label D B → L) (decode : L → Option (Label D B))
    (inverse : ∀ l z, decode l = some z ↔ l = encode z)
    (letters : ∀ e, List (D e)) (views : ∀ a, List (State p D a))
    (full : ∀ e z, z ∈ letters e) (cover : ∀ a z, z ∈ views a)
    (hd : ∀ e, Fintype.card (D e) ≤ d) (hb : ∀ a, Fintype.card (State p D a) ≤ b) :
    Frame L K d b where
  v := v
  n := n
  r := r
  p := p
  D := D
  B := B
  P := P
  C a := (M a).reduced ρ (hB' a)
  ket a := ρ ∘ (M a).ket
  compatible := hc
  dual := by
    refine ⟨fun a => ρ ∘ (M a).dual,fun a => ⟨?_,(M a).reduced_eigenlines ρ (hB' a),
      (M a).paired ρ⟩⟩
    simpa only [Function.comp_apply,map_sum,map_mul,map_one] using congrArg ρ (M a).normalization
  encode := encode
  decode := decode
  inverse := inverse
  letters := letters
  views := views
  full := full
  cover := cover
  hd := hd
  hb := hb
  hD := hD
  hB := hB

end Reduction

end Mixed

end Holant.Quadratic

