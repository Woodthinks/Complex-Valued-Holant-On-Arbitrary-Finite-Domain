import Holant.RecognitionLocus
import Holant.BinaryWitness

/-! Every flattening condition keeps its original order of positions.
At fixed arity we may choose one of finitely many cuts or matchings. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Oracle.Recognition
open Structure MvPolynomial BinaryFactors
open scoped Classical
variable {D A ι : Type} {n : ℕ} {z : A → ι → ℂ}

def PolynomialTensor (z : A → ι → ℂ) (T : A → Tensor D n) : Prop :=
  ∃ p : (Fin n → D) → MvPolynomial ι ℤ, ∀ x a,
    eval₂Hom (algebraMap ℤ ℂ) (z a) (p x) = T a x

variable {T : A → Tensor D n}

theorem PolynomialTensor.splits (h : PolynomialTensor z T) (s : Finset (Fin n)) :
    Locus z (fun a => Splits (T a) s) := by
  obtain ⟨p,hp⟩ := h
  let minor (x y : Fin n → D) := p x * p y - p (mix s x y) * p (mix s y x)
  refine Locus.congr (P := fun a => ∀ x y, eval₂Hom (algebraMap ℤ ℂ) (z a)
    (minor x y) = 0) (Locus.all fun x => Locus.all fun y => Locus.zero z (minor x y)) ?_
  intro a
  rw [splits_iff_minors]
  simp only [MinorsVanish,minor,map_sub,map_mul,hp,sub_eq_zero]

theorem PolynomialTensor.pairing (h : PolynomialTensor z T) (he : Even n) :
    Locus z (fun a => Pairing (T a)) := by
  let J := {p : Fin n → Fin (n / 2) // ∀ j, (block p j).card = 2}
  let R := fun a (p : J) => ∀ j, Splits (T a) (block p.val j)
  have closed (p : J) : Locus z (fun a => R a p) :=
    Locus.all fun j => h.splits (block p.val j)
  apply (Locus.any (R := R) closed).congr
  intro a
  rw [pairing_iff_minors,and_iff_right he]
  exact ⟨fun ⟨p,hp⟩ => ⟨p.val,p.property,fun j => (splits_iff_minors _ _).mp (hp j)⟩,
    fun ⟨p,hp,e⟩ => ⟨⟨p,hp⟩,fun j => (splits_iff_minors _ _).mpr (e j)⟩⟩

theorem PolynomialTensor.decomposable {T : A → Tensor D 4} (h : PolynomialTensor z T) :
    Locus z (fun a => ¬Indecomposable (T a)) := by
  let J := {s : Finset (Fin 4) // 0 < s.card ∧ s.card < 4}
  let R := fun a (s : J) => Splits (T a) s.val
  apply (Locus.any (R := R) fun s => h.splits s.val).congr
  intro a
  constructor
  · rintro ⟨s,hs⟩ hi
    exact hi.2 s.val s.property.1 s.property.2 hs
  · intro bad
    by_cases hz : T a = 0
    · refine ⟨⟨{0},by decide⟩,?_⟩
      unfold R
      rw [hz,splits_iff_minors]
      exact fun _ _ => rfl
    by_contra no
    exact bad ⟨hz,fun s hp hn cut => no ⟨⟨s,hp,hn⟩,cut⟩⟩

theorem PolynomialTensor.square (h : PolynomialTensor z T) :
    PolynomialTensor z (fun a => BinaryFactors.square (T a)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨fun x => ∏ b : Bool, p (fun i => x (squareOrder n ⟨b,i⟩)),fun x a => ?_⟩
  simp only [map_prod,hp,BinaryFactors.square]

end Holant.Oracle.Recognition
