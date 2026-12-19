import Holant.ScalarLift

/-! Realization of a flow network by local conditional branches.
The only conditions used for simultaneous detection are liveness
and proportionality of each reduced state to its selected sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Network
open Matrix Finset Many.Local Pauli Pauli.Change
open scoped Classical
variable {V E Ω B T D : Type} {L : E → Type} {A I : V → Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype B] [Fintype Ω] [DecidableEq Ω]
    {P : Network L A} {n : T → Cell A → ℕ}
    {pin : (Σ v,I v) ≃ E × Bool} {M : ∀ e,L e → Channel.Op D}
    {f : ∀ v,(I v → D) → ℂ}
    {g : ∀ v,A v → (I v → D) → ℂ}

structure Branches (P : Network L A) (pin : (Σ v,I v) ≃ E × Bool)
    (M : ∀ e,L e → Channel.Op D) (f : ∀ v,(I v → D) → ℂ)
    (g : ∀ v,A v → (I v → D) → ℂ) where
  K : ∀ v,A v → I v → Channel.Op D
  fitted : ∀ (x : ∀ v,A v) (p : Σ v,I v),
    K p.1 (x p.1) p.2 = orient (M (pin p).1
      (P.label (pin p).1 (pin p).2 (x (P.site (pin p).1 (pin p).2)))) (pin p).2
  filter : ∀ v a, g v a = kron (K v a) *ᵥ f v
  live : ∀ v a, g v a ≠ 0
  uniform : ∀ v a i, ∃ c : ℂ, c ≠ 0 ∧
    reduced (g v a) (Change.Bundle.one (fun _ : I v => D) i) = c • K v a i

namespace Cover
variable (F : P.Cover n B Ω)

def graph (g : ∀ v,A v → (I v → D) → ℂ) (t : T) (b : B) (v : Ω × V) :=
  g v.2 (F.word t b v.1 v.2)

def pack (pin : (Σ v,I v) ≃ E × Bool) (g : ∀ v,A v → (I v → D) → ℂ)
    (t : T) (b : B) := tensor (liftPin pin F.edge) (F.graph g t b)

def sector (M : ∀ e,L e → Channel.Op D) (t : T) (b : B) (z : Ω × E) :=
  M z.2 (F.labels t b z)

variable (R : Branches P pin M f g)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq D] [Fintype Ω] [DecidableEq Ω] in
theorem direction (t : T) (b : B) (p : Σ v, copies Ω I v) :
    R.K p.1.2 (F.word t b p.1.1 p.1.2) p.2 =
      inside (liftPin pin F.edge) (F.sector M t b) p := by
  rcases p with ⟨⟨q,v⟩,i⟩
  have ha (z : E × Bool) :
      orient (M z.1 (P.label z.1 z.2 (F.word t b q (P.site z.1 z.2)))) z.2 =
      orient (F.sector M t b (if z.2 then (F.edge z.1).symm q else q,z.1)) z.2 := by
    rcases z with ⟨e,_|_⟩
    · rfl
    · have a := F.paired t b ((F.edge e).symm q) e
      rw [Equiv.apply_symm_apply] at a
      exact congrArg (fun j => orient (M e j) true) a
  exact (R.fitted (F.word t b q) ⟨v,i⟩).trans (ha _)

include R in
omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq D] [DecidableEq Ω] in
theorem packed_choice (t : T) (b : B) :
    F.pack pin g t b = tensor (liftPin pin F.edge)
      (chosen (liftPin pin F.edge) (fun v => f v.2) (F.sector M t b)) := by
  apply congrArg (tensor _)
  funext v
  rw [graph,R.filter]
  exact congrArg (fun u => kron u *ᵥ f v.2)
    (funext fun i => F.direction R t b ⟨v,i⟩)

include R in
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq D] [Fintype Ω] [DecidableEq Ω] in
theorem ray (t : T) (b : B) (z : (Ω × E) × Bool) :
    ∃ c : ℂ,c ≠ 0 ∧ marginal (copies Ω I) (fun _ => D) (F.graph g t b)
      ((liftPin pin F.edge).symm z) = c • orient (F.sector M t b z.1) z.2 := by
  let p := (liftPin pin F.edge).symm z
  obtain ⟨c,hc,he⟩ := R.uniform p.1.2 (F.word t b p.1.1 p.1.2) p.2
  have a := F.direction R t b p
  rw [inside,show liftPin pin F.edge p = z from Equiv.apply_symm_apply _ _] at a
  exact ⟨c,hc,he.trans (congrArg (c • ·) a)⟩

include R in
omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq D] [DecidableEq Ω] in
theorem pack_live (t : T) (b : B) : F.pack pin g t b ≠ 0 :=
  tensor_live _ _ (fun _ => R.live _ _)

include R in
theorem pack_balanced (t : T) (b : B) : Many.Balanced (F.pack pin g t b) := by
  apply tensor_balanced (I := copies Ω I) (liftPin pin F.edge) (F.graph g t b) (fun _ => R.live _ _)
  intro z
  obtain ⟨x,hx,l⟩ := F.ray R t b (z,false)
  obtain ⟨y,_,r⟩ := F.ray R t b (z,true)
  refine ⟨y/x,?_⟩
  rw [l,r,Matrix.transpose_smul,smul_smul,div_mul_cancel₀ _ hx]
  exact congrArg (y • ·) (Matrix.transpose_transpose _)

end Cover
end Holant.PhaseFlow.Network
