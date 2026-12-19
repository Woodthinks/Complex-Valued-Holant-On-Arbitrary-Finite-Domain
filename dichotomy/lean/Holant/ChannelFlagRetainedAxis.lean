import Holant.MachinePureRetained
import Holant.ClassicalKron

/-! Splitting positions and words at a retained set. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Matrix Channel Bundle Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I}
  (r : h.Retained s)


def position : ↥s ⊕ h.LeftOut s × Bool ≃ I :=
  ((Equiv.sumCongr (Equiv.refl _) r.outside).trans
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl I)
       (p := fun i => i ∈ sᶜ) (q := fun i => i ∉ s) (fun _ => Finset.mem_compl)))).trans
    (Equiv.sumCompl (fun i => i ∈ s))

def positions : ↥s ⊕ h.LeftOut s ⊕ h.LeftOut s ≃ I :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective
    (Sum.elim (fun p => (p,false)) (fun p => (p,true))) (by
      constructor
      · rintro (p|p) (q|q) <;> simp
      · rintro ⟨p,_|_⟩
        · exact ⟨.inl p,rfl⟩
        exact ⟨.inr p,rfl⟩))).trans r.position

include r in
theorem all_positions (z : I → ℂ) :
    ∏ i,z i = (∏ i : s,z i.val) *
      ∏ p : h.LeftOut s,z p.val.val.1 * z p.val.val.2 := by
  rw [← r.position.prod_comp z,Fintype.prod_sum_type,Fintype.prod_prod_type]
  apply congrArg (_ * ·)
  exact prod_congr rfl fun p _ => by rw [Fintype.prod_bool,mul_comm]; rfl

def assignments : Slice D sᶜ ≃ (∀ p : h.LeftOut s, h.Joint p.val) :=
  Equiv.ofBijective (fun x p => (x (r.endAt p false),x (r.endAt p true))) (by
    constructor
    · intro x y he
      funext i
      obtain ⟨⟨p,_|_⟩,rfl⟩ := r.outside.surjective i
      · exact congrArg Prod.fst (congrFun he p)
      exact congrArg Prod.snd (congrFun he p)
    intro y
    let B : ↥(sᶜ) → Type := fun i => D i.val
    let x : ∀ q,B (r.outside q) := fun q => match q with
      | (p,false) => (y p).1
      | (p,true) => (y p).2
    refine ⟨Equiv.piCongrLeft B r.outside x,?_⟩
    funext p
    change ((Equiv.piCongrLeft B r.outside x) (r.outside (p,false)),
      (Equiv.piCongrLeft B r.outside x) (r.outside (p,true))) = _
    rw [Equiv.piCongrLeft_apply_apply,Equiv.piCongrLeft_apply_apply]
    rfl)

def letters : Config D ≃ Slice D s × (∀ p : h.LeftOut s, h.Joint p.val) :=
  ((Bundle.view D s).split (Bundle.view D sᶜ) rfl).trans
    (Equiv.prodCongr (Equiv.refl _) r.assignments)

end Holant.Pauli.Change.Ready.Retained
