import Holant.MachineRegisteredSeedField
import Holant.MachineCutFrobenius

/-! Intrinsic lines need no preferred numbering to descend. Frobenius
acts on the set of distinct projectors even when the list has repetitions. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {J₀ J Ω : Type} [Field J₀] [Fintype J₀] [Field J] [Fintype J]
  [Algebra J₀ J] [Field Ω] [Algebra J₀ Ω] [IsAlgClosed Ω]
  {A : Type} [Fintype A] (θ : J →+* Ω)

def frobenius (J₀ Ω : Type) [Field J₀] [Fintype J₀] [Field Ω] [Algebra J₀ Ω]
    [IsAlgClosed Ω] : Ω ≃+* Ω :=
  let u := System.frob J₀ Ω
  RingEquiv.ofBijective u ⟨u.injective,fun z => IsAlgClosed.exists_pow_nat_eq z Fintype.card_pos⟩

theorem descend_range {Y : Type} {m : ℕ} (size : Fintype.card A ≤ m)
    (degree : m.factorial ∣ Module.finrank J₀ J) (P : A → Matrix Y Y Ω)
    (closed : ∀ a,∃ b,P b = (P a).map (frobenius J₀ Ω)) :
    ∃ Q : A → Matrix Y Y J,∀ a,(Q a).map θ = P a := by
  let T := Set.range P
  let into : A → T := fun a => ⟨P a,a,rfl⟩
  have onto : Function.Surjective into := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  have finite : Fintype.card T ≤ m := (Fintype.card_le_of_surjective into onto).trans size
  let σ := frobenius J₀ Ω
  let step : T → T := fun a => ⟨a.val.map σ,by
    obtain ⟨x,hx⟩ := a.property
    exact (hx ▸ closed x)⟩
  have inj : Function.Injective step := by
    intro a b h
    refine Subtype.ext (Matrix.ext fun i j => σ.injective ?_)
    exact congrArg (fun y : T => y.val i j) h
  let perm := Equiv.ofBijective step (Finite.injective_iff_bijective.mp inj)
  obtain ⟨q,hq⟩ := Extension.permuted θ finite degree
    (fun u : T => fun pair : Y × Y => u.val pair.1 pair.2) perm (fun _ _ => rfl)
  exact ⟨fun a => Matrix.of fun i j => q (into a) (i,j),
    fun a => Matrix.ext fun i j => hq (into a) (i,j)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

theorem descend (f : (∀ i,D i) → Ω) (j : I) (free : I → Prop)
    (fixed : ∀ x,f x ^ Fintype.card J₀ = f x)
    {m : ℕ} (size : Fintype.card A ≤ m) (degree : m.factorial ∣ Module.finrank J₀ J)
    (P : A → Matrix (D j × D j) (D j × D j) Ω)
    (all : ∀ M,Projected f j free M ↔ ∃ a,P a = M) :
    ∃ Q : A → Matrix (D j × D j) (D j × D j) J,∀ a,(Q a).map θ = P a := by
  apply descend_range θ size degree P
  intro a
  exact (all _).mp (projected_map (frobenius J₀ Ω) f j fixed ((all _).mpr ⟨a,rfl⟩))

end Holant.Oracle.Chart.Seed
