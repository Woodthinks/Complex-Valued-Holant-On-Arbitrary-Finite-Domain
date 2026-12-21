import Framework.Stable
import Framework.Interpolation
import Holant.WordMatrix

/-! Simultaneous chain interpolation. The argument uses stabilizing spans in
each degree, so coincident products of eigenvalues require no extra case. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Chain
open Holant.Interpolation Matrix Submodule Module
variable {D : Type} [Fintype D] [DecidableEq D]
variable {T U : Matrix D D ℂ} {n : ℕ}

/-- Starting from any positive length, the stable inverse and projector
are in the cone of longer chains. -/
theorem Stable.available (h : Stable T U n) (b : ℕ) (j : ℕ) :
    tab (U * T^j) ∈ cone ((fun k => tab (T^k)) '' Set.Ici b) := by
  apply mem_cone_of_powers
  intro r
  let w := fun k : ℕ => power r (tab (T^k))
  obtain ⟨k,hk,e⟩ := stabilizes w (max b n)
  have kn : n ≤ k := le_trans (le_max_right _ _) hk
  have kb : b ≤ k := le_trans (le_max_left _ _) hk
  let A := T ^ j * U ^ (k+1)
  let L := liftPower r (liftLeft D A)
  have eval (i : ℕ) : L (w i) = power r (tab (A * T^i)) := by
    rw [← left_action]
    exact liftPower_power _ _ _
  have le : tailSpan w (k+k+1) ≤ (tailSpan w b).comap L := by
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    change k+k+1 ≤ m at hm
    let i := m - (k+1)
    have mi : i + (k+1) = m := Nat.sub_add_cancel (by omega)
    rw [SetLike.mem_coe,mem_comap,eval]
    change power r (tab (T^j * U^(k+1) * T^m)) ∈ _
    rw [mul_assoc,← mi,h.cancel_many (k+1) (k := i) (by omega),← pow_add]
    exact tail_mem w (show b ≤ j+i by omega)
  have v : w k ∈ tailSpan w k := tail_mem _ le_rfl
  rw [e] at v
  have t := mem_comap.mp (le v)
  rw [eval] at t
  dsimp only [A] at t
  rw [mul_assoc,h.recover kn,← (h.comm.pow_right j).eq] at t
  rw [layer,Set.image_image]
  exact t

theorem chain_word (T : Matrix D D ℂ) (b : ℕ) (l : List Unit) :
    run (fun _ : Unit => liftLeft D T) (tab (T^b)) l = tab (T ^ (l.length + b)) := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run,ih,List.length_cons,Nat.succ_add,pow_succ']
    exact left_action _ _

def bound (D : Type) [Fintype D] (r : ℕ) := (Fintype.card (D × D) + r - 1).choose r

/-- A single list works for every surrounding contraction at fixed multiplicity
and for all translations of the inverse, including the stable projector.
The count here is the ambient symmetric-power bound. -/
theorem Stable.queries (h : Stable T U n) (b r : ℕ) :
    ∃ s : Finset (List Unit), s.card ≤ bound D r ∧
      (∀ i ∈ s, b ≤ i.length + b ∧ i.length + b ≤ bound D r + b) ∧
      ∀ j : ℕ, ∃ c : s → ℂ, ∀ L : Dual ℂ ((Fin r → D × D) → ℂ),
        L (power r (tab (U*T^j))) =
          ∑ i : s, c i * L (power r (tab (T^(i.val.length+b)))) := by
  let f := run (fun _ : Unit => liftLeft D T) (tab (T^b))
  have le : ((fun k => tab (T^k)) '' Set.Ici b) ⊆ Set.range f := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨List.replicate (k-b) (),by
      rw [show f _ = _ from chain_word T b _,List.length_replicate,Nat.sub_add_cancel hk]⟩
  obtain ⟨s,hs,hl,z⟩ := Interpolate.short_sample (fun _ : Unit => liftLeft D T) (tab (T^b)) r
  refine ⟨s,hs,fun i hi => ⟨by omega,Nat.add_le_add_right (hl i hi) _⟩,fun j => ?_⟩
  have t : tab (U*T^j) ∈ cone (Set.range f) := by
    apply hull_mono _ (h.available b j)
    rintro _ ⟨a,v,hv,rfl⟩
    exact ⟨a,v,le hv,rfl⟩
  obtain ⟨c,ec⟩ := z _ t
  refine ⟨c,fun L => ?_⟩
  simpa only [chain_word] using ec L

end Holant.Framework.Chain
