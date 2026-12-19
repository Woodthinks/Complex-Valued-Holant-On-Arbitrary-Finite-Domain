import Holant.ClassicalRouteStream
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Reversing a recurrent periodic word gives a physically realized
formal stream. Reversal is an involution and reverses the shift. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Unregistered

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  (hf : W.Flat f) (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
  (H : Pauli.Physical S)

def reverseWord (q : ℕ) (a : ℕ → W.Formal) : ℕ → W.Formal :=
  fun n => W.oppositeFormal he (a (q-n%q))

private theorem periodic_repeat {X : Type} {q : ℕ} {a : ℕ → X}
    (ha : ∀ k, a (k+q) = a k) (i j : ℕ) : a (i+q*j) = a i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,ha,ih]

private theorem periodic_mod {X : Type} {q : ℕ} {a : ℕ → X}
    (ha : ∀ k, a (k+q) = a k) (i : ℕ) : a (i%q) = a i := by
  conv_rhs => rw [← Nat.mod_add_div i q,periodic_repeat ha]

include he in
def reverseAt {q : ℕ} (hq : 0 < q) (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k)
    (a : Lists hf hs) : Lists hf hs := by
  use reverseWord (he := he) q a.val
  obtain ⟨x,e⟩ := a.property
  obtain ⟨y,h⟩ := reversed_prefix (he := he) hf hs H x q
  refine ⟨y,funext fun n => ?_⟩
  change trace hf hs y n = W.oppositeFormal he (a.val (q-n%q))
  exact (periodic_mod (hp y) n).symm.trans ((h _ (Nat.le_of_lt (Nat.mod_lt _ hq))).trans
    (congrArg (W.oppositeFormal he) (congrFun e _)))

theorem reverseAt_involutive {q : ℕ} (hq : 0 < q) (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k) :
    Function.Involutive (reverseAt (he := he) hf hs H hq hp) := by
  intro a
  obtain ⟨x,e⟩ := a.property
  apply Subtype.ext
  funext n
  change W.oppositeFormal he (W.oppositeFormal he (a.val (q-(q-n%q)%q))) = a.val n
  have hpeer (i : ℕ) : W.oppositeFormal he (W.oppositeFormal he (a.val i)) = a.val i := by
    rw [← congrFun e i]
    change W.oppositeFormal he (W.oppositeFormal he (formalAt ((next hf hs)^[i] x).val)) = _
    rw [← formal_peer (he := he),← formal_peer (he := he),peer_self]
    rfl
  rw [hpeer]
  have hmod : a.val (n%q) = a.val n := by
    rw [← e]
    exact periodic_mod (hp x) n
  by_cases hz : n%q = 0
  · rw [hz,Nat.sub_zero,Nat.mod_self,Nat.sub_zero,← hmod,hz,← e]
    simpa only [Nat.zero_add] using hp x 0
  have ht : (q-n%q)%q = q-n%q := Nat.mod_eq_of_lt (by omega : q-n%q < q)
  rw [ht,show q-(q-n%q) = n%q by have := Nat.mod_lt n hq; omega,hmod]

def reversePerm {q : ℕ} (hq : 0 < q) (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k) :
    Equiv.Perm (Lists hf hs) :=
  ⟨reverseAt (he := he) hf hs H hq hp,reverseAt (he := he) hf hs H hq hp,
    reverseAt_involutive (he := he) hf hs H hq hp,reverseAt_involutive (he := he) hf hs H hq hp⟩

theorem shift_reverse_shift {q : ℕ} (hq : 0 < q) (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k)
    (a : Lists hf hs) :
    shift (he := he) hf hs H (reverseAt (he := he) hf hs H hq hp (shift (he := he) hf hs H a)) =
      reverseAt (he := he) hf hs H hq hp a := by
  obtain ⟨x,e⟩ := a.property
  apply Subtype.ext
  funext n
  change W.oppositeFormal he (a.val (q-(n+1)%q+1)) = W.oppositeFormal he (a.val (q-n%q))
  apply congrArg (W.oppositeFormal he)
  have hq' := Nat.mod_lt n hq
  have h : (n+1)%q = (n%q+1)%q := by
    rw [Nat.add_mod n 1,Nat.add_mod (n%q) 1,Nat.mod_mod]
  rw [h]
  by_cases hs : n%q+1 < q
  · rw [Nat.mod_eq_of_lt hs,show q-(n%q+1)+1 = q-n%q by omega]
  have hs' : n%q+1 = q := by omega
  rw [hs',Nat.mod_self,Nat.sub_zero,show q-n%q=1 by omega,← e,Nat.add_comm q 1,hp]

theorem reverse_different_cycle (hr : W.Recurrent f) (hfull : W.FullAt f)
    {q : ℕ} (hq : 0 < q) (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k) (a : Lists hf hs) :
    ¬(shiftPerm (he := he) hf hs H hr).SameCycle a (reversePerm (he := he) hf hs H hq hp a) := by
  let _ : Finite (Lists hf hs) := Set.finite_range _
  intro h
  obtain ⟨v,hv⟩ := h.exists_nat_pow_eq
  obtain ⟨x,hx⟩ := a.property
  let b := trace hf hs x
  let k := v%q
  have hk : k < q := Nat.mod_lt _ hq
  have e (i : ℕ) (hi : i ≤ q) : b (i+k) = W.oppositeFormal he (b (q-i)) := by
    have e' := shift_apply_pow (he := he) hf hs H hr a v i
    rw [hv] at e'
    change W.oppositeFormal he (a.val (q-i%q)) = a.val (i+v) at e'
    rw [← hx,← Nat.mod_add_div v q,← Nat.add_assoc,periodic_repeat (hp x)] at e'
    by_cases hi' : i = q
    · subst i
      simp only [Nat.mod_self,Nat.sub_zero,Nat.sub_self] at e' ⊢
      have hclose : b q = b 0 := by simpa only [Nat.zero_add] using hp x 0
      change W.oppositeFormal he (b q) = b (q+k) at e'
      rw [hclose] at e'
      exact e'.symm
    rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hi hi')] at e'
    exact e'.symm
  let p := (q+k)/2
  have hpk : k ≤ p := by unfold p; omega
  rcases Nat.mod_two_eq_zero_or_one (q+k) with h|h
  · have ee := e (p-k) (by unfold p; omega)
    rw [Nat.sub_add_cancel hpk,show q-(p-k)=p by unfold p; omega] at ee
    exact oppositeFormal_ne_self (b p) ee.symm
  have ee := e (p+1-k) (by unfold p; omega)
  rw [Nat.sub_add_cancel (hpk.trans (Nat.le_succ _)),show q-(p+1-k)=p by unfold p; omega] at ee
  exact trace_nonbacktracking hf hs hfull x p ee.symm

abbrev Cycles (F : Equiv.Perm (Lists hf hs)) := Quotient (Equiv.Perm.SameCycle.setoid F)

def reverseCycle (hr : W.Recurrent f) {q : ℕ} (hq : 0 < q)
    (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k) :
    Cycles hf hs (shiftPerm (he := he) hf hs H hr) → Cycles hf hs (shiftPerm (he := he) hf hs H hr) := by
  let F := shiftPerm (he := he) hf hs H hr
  let R := reversePerm (he := he) hf hs H hq hp
  have hRi : R⁻¹ = R := rfl
  have hR (a : Lists hf hs) : R (R a) = a := reverseAt_involutive (he := he) hf hs H hq hp a
  have heq : R * F * R⁻¹ = F⁻¹ := by
    apply Equiv.ext
    intro a
    apply F.injective
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hRi]
    change F (R (F (R a))) = F (F.symm a)
    rw [F.apply_symm_apply]
    have h := shift_reverse_shift (he := he) hf hs H hq hp (R a)
    change F (R (F (R a))) = R (R a) at h
    exact h.trans (hR a)
  refine Quotient.map R ?_
  intro a b hab
  have h := Equiv.Perm.SameCycle.conj (g := R) hab
  rw [heq] at h
  exact h.of_inv

theorem reverseCycle_involutive (hr : W.Recurrent f) {q : ℕ} (hq : 0 < q)
    (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k) :
    Function.Involutive (reverseCycle (he := he) hf hs H hr hq hp) := by
  intro a
  refine Quotient.inductionOn a fun a => ?_
  exact congrArg Quotient.mk'' (reverseAt_involutive (he := he) hf hs H hq hp a)

theorem choose_oriented_cuts (hr : W.Recurrent f) (hfull : W.FullAt f) :
    ∃ (q : ℕ) (hq : 0 < q) (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k),
      let F := shiftPerm (he := he) hf hs H hr
      let reverse := reverseCycle (he := he) hf hs H hr hq hp
      ∃ (cut : Cycles hf hs F → Lists hf hs) (keep : Cycles hf hs F → Prop),
        (∀ a, Quotient.mk'' (cut a) = a) ∧ (∀ a, keep (reverse a) ↔ ¬ keep a) := by
  obtain ⟨q,hq,hp⟩ := periodic_lists (he := he) hf hs H hr
  let F := shiftPerm (he := he) hf hs H hr
  let R := reverseCycle (he := he) hf hs H hr hq hp
  let _ : Finite (Lists hf hs) := Set.finite_range _
  let _ : Fintype (Cycles hf hs F) := Fintype.ofFinite _
  let e := Fintype.equivFin (Cycles hf hs F)
  have hr' (a : Cycles hf hs F) : R a ≠ a := by
    refine Quotient.inductionOn a fun b h => ?_
    apply reverse_different_cycle (he := he) hf hs H hr hfull hq hp b
    exact Quotient.exact h.symm
  refine ⟨q,hq,hp,Quotient.out,fun a => e a < e (R a),Quotient.out_eq,fun a => ?_⟩
  have hi := reverseCycle_involutive (he := he) hf hs H hr hq hp a
  change e (R a) < e (R (R a)) ↔ ¬e a < e (R a)
  rw [show R (R a) = a from hi,not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (fun h => hr' a (e.injective h)))

end Holant.Pauli.Sites.Selection.Unregistered
