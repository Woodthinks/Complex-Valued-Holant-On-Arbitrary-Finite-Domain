import Holant.MachineRegisteredRetained
import Holant.ChannelFlagRetainedRotate

/-! Rotating a retained row preserves all of its retained pure pair factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Bundle Matrix Channel
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)

abbrev freeEnd (i : h.Alone) : s := ⟨i.val,r.free _ i.property⟩

abbrev KeptLetters := Config h.Loose × (∀ p : h.Taken s, h.Joint p.val)

def keptLetters : Slice D s ≃ KeptLetters (h:=h) (s:=s) :=
  Equiv.ofBijective (fun x => (fun i => x (r.freeEnd i),fun p => (x (r.keptEnd p false),x (r.keptEnd p true)))) (by
    constructor
    · intro x y he
      funext i
      obtain ⟨q,rfl⟩ := r.inside.surjective i
      rcases q with i|⟨p,_|_⟩
      · exact congrFun (congrArg Prod.fst he) i
      · exact congrArg Prod.fst (congrFun (congrArg Prod.snd he) p)
      · exact congrArg Prod.snd (congrFun (congrArg Prod.snd he) p)
    · rintro ⟨a,b⟩
      let H : s → Type := fun i => D i.val
      let y : ∀ q, H (r.inside q) := fun q => match q with
        | .inl i => a i
        | .inr (p,false) => (b p).1
        | .inr (p,true) => (b p).2
      let z := Equiv.piCongrLeft H r.inside y
      refine ⟨z,Prod.ext ?_ ?_⟩
      · funext i
        exact Equiv.piCongrLeft_apply_apply H r.inside y (.inl i)
      · funext p
        exact Prod.ext (Equiv.piCongrLeft_apply_apply H r.inside y (.inr (p,false)))
          (Equiv.piCongrLeft_apply_apply H r.inside y (.inr (p,true))))

include r in
theorem kept_prod (u : s → ℂ) :
    (∏ i,u i) = (∏ i : h.Alone,u (r.freeEnd i)) *
      ∏ p : h.Taken s,u (r.keptEnd p false) * u (r.keptEnd p true) := by
  rw [← r.inside.prod_comp u,Fintype.prod_sum_type,Fintype.prod_prod_type]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun p _ => by rw [Fintype.prod_bool,mul_comm]; rfl

variable [∀ i, DecidableEq (D i)] (Q : h.Family) (z : Config D) (F : ∀ i, Op (D i))

def rotatedFree (x : Slice D s) : ℂ :=
  ∑ a : Config h.Loose,
    (∏ i : h.Alone,F i.val (x (r.freeEnd i)) (a i)) * h.residual Q z a

def keptFactor (x : Slice D s) (p : h.Taken s) : ℂ :=
  moved Q F p.val (x (r.keptEnd p false)) (x (r.keptEnd p true))

theorem rotated_registered (x : Slice D s) :
    (sliceFrame s F *ᵥ r.registered Q z) x = r.rotatedFree Q z F x * ∏ p, r.keptFactor Q F x p := by
  let left (a : Config h.Loose) :=
    (∏ i : h.Alone,F i.val (x (r.freeEnd i)) (a i)) * h.residual Q z a
  let term (p : h.Taken s) (w : h.Joint p.val) :=
    (F p.val.val.1 (x (r.keptEnd p false)) w.1 * F p.val.val.2 (x (r.keptEnd p true)) w.2) *
      (Q p.val).W w.1 w.2
  have hx : (sliceFrame s F *ᵥ r.registered Q z) x =
      ∑ a : KeptLetters (h:=h) (s:=s), left a.1 * ∏ p, term p (a.2 p) := by
    change (∑ a : Slice D s, (∏ i : s,F i.val (x i) (a i)) * r.registered Q z a) = _
    rw [← r.keptLetters.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [r.kept_prod (fun i => F i.val (x i) (a i)),registered,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    rfl
  have hp : (∑ b : ∀ p : h.Taken s,h.Joint p.val,∏ p, term p (b p)) =
      ∏ p, r.keptFactor Q F x p := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_congr rfl fun p _ => (matrix_change _ _ _ _ _).symm
  rw [hx,Fintype.sum_prod_type,← hp]
  simp only [← Finset.mul_sum,← Finset.sum_mul,rotatedFree,left]

theorem rotated_registered_cut (p : h.Taken s) (x y : Slice D s)
    (same : ∀ i : s, (∀ b, i ≠ r.keptEnd p b) → x i = y i) :
    (sliceFrame s F *ᵥ r.registered Q z) x * r.keptFactor Q F y p =
      (sliceFrame s F *ᵥ r.registered Q z) y * r.keptFactor Q F x p := by
  have hfree : r.rotatedFree Q z F x = r.rotatedFree Q z F y := by
    unfold rotatedFree
    refine Finset.sum_congr rfl fun a _ => congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    have hn (b : Bool) : r.freeEnd i ≠ r.keptEnd p b := by
      intro eq
      have e : i.val = h.tip p.val b := congrArg Subtype.val eq
      have edge := h.linked p.val b
      rw [← e] at edge
      exact i.property _ edge
    rw [same (r.freeEnd i) hn]
  let other := (Finset.univ : Finset (h.Taken s)).erase p
  have hrest : (∏ q ∈ other,r.keptFactor Q F x q) = ∏ q ∈ other,r.keptFactor Q F y q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hn (b t : Bool) : r.keptEnd q b ≠ r.keptEnd p t := by
      intro he
      have he' : h.tip q.val b = h.tip p.val t := congrArg Subtype.val he
      exact (Finset.ne_of_mem_erase hq) (Subtype.ext (h.tips he').1)
    unfold keptFactor
    rw [same (r.keptEnd q false) (hn false),same (r.keptEnd q true) (hn true)]
  have isolate (a : Slice D s) : (sliceFrame s F *ᵥ r.registered Q z) a =
      (r.rotatedFree Q z F a * ∏ q ∈ other,r.keptFactor Q F a q) * r.keptFactor Q F a p := by
    rw [r.rotated_registered Q z F a,← Finset.prod_erase_mul _ _ (Finset.mem_univ p),mul_assoc]
  rw [isolate x,isolate y,hfree,hrest,mul_right_comm]

end Holant.Pauli.Change.Ready.Retained
