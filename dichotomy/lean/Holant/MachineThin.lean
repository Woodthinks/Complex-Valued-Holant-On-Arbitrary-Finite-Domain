import Holant.MachinePinProcess

/-! The frontier has at most the number of colors many entries, and
all links point into the bank immediately below. -/

set_option autoImplicit false
namespace Holant.Oracle.Traceback
open Transitions ClassicalSum ClassicalSum.Learning
variable {ι C : Type} {D : ι → Type}

def Thin (k m : ℕ) (g : Trail D) :=
  g.back.length ≤ k ∧ ∀ z ∈ g.back, z.2 < m

theorem start_thin (k m : ℕ) (f : Table D) : Thin k m (start f) := by
  simp [Thin,start]

theorem Thin.mono {k m : ℕ} {g : Trail D} (h : Thin k m g) {n t : ℕ}
    (hk : k ≤ n) (hm : m ≤ t) : Thin n t g :=
  ⟨h.1.trans hk,fun z hz => (h.2 z hz).trans_le hm⟩

theorem Thin.extend {k m : ℕ} {g : Trail D} (h : Thin k m g) {z : Link D} (hz : z.2 < m) :
    Thin (k+1) m (Traceback.extend g z) := by
  refine ⟨Nat.succ_le_succ h.1,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hz
  · exact h.2 t ht

variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)

theorem extend_thin {k : ℕ} {v : List (Trail D)}
    (h : ∀ t ∈ v, Thin k c.devices.length t) {g : Trail D}
    (hg : g ∈ extendAll o (c.devices.map Device.table) k v) :
    Thin (k+1) c.devices.length g := by
  obtain ⟨t,ht,hg'⟩ := List.mem_flatMap.mp hg
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg'
  apply (h t ht).extend
  have hp := (List.mem_filter.mp hz).1
  rw [tags_eq] at hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact i.isLt

variable (u : Row D) (r : ℕ)
variable [DecidableEq C] (color : Row D → C)

theorem explore_good {k : ℕ} {v : List (Trail D)}
    (he : explore o u r color test c k = .ok v) :
    (v.map (fun g => color (act g.table u))).Nodup ∧
      ∀ g ∈ v, Thin k c.devices.length g := by
  induction k generalizing v with
  | zero => cases he; simp [start_thin]
  | succ k ih =>
    rw [explore] at he
    split at he
    · cases ht : explore o u r color test c k with
      | error _ => simp [ht,Except.bind] at he
      | ok gs =>
        simp only [ht,Except.bind] at he
        split at he
        · contradiction
        · cases he
          exact ⟨retain_nodup _ _,fun _ hm => extend_thin o c (ih ht).2 (retain_subset _ hm)⟩
    · cases he; simp [start_thin]

theorem explore_width [Fintype C] {k : ℕ} {v : List (Trail D)}
    (he : explore o u r color test c k = .ok v) : v.length ≤ Fintype.card C := by
  have m := List.toFinset_card_of_nodup (explore_good o test c u r color he).1
  rw [List.length_map] at m
  exact m.symm.le.trans (Finset.card_le_univ _)

variable (l i : ι) (s : D l) (a : D i)

theorem pick_thin {g : Trail D} (he : pick o test c u r l i s a = .ok (some g)) :
    Thin (Fintype.card ι) c.devices.length g := by
  unfold pick at he
  cases ht : explore o u r (pairColor l i) test c (Fintype.card ι) with
  | error _ => simp [ht,Except.bind] at he
  | ok gs =>
    simp only [ht,Except.bind,Except.ok.injEq] at he
    exact (explore_good o test c u r _ ht).2 _ (List.mem_of_find?_eq_some he)

theorem trial_thin (k : Key D) {g : Trail D} (he : trial o test c l s k = .ok (some g)) :
    Thin (Fintype.card ι) c.devices.length g := by
  unfold trial at he
  cases ht : c.seed with
  | none => simp [ht] at he
  | some x =>
    cases hw : pick o test c x 0 l k.1 s k.2.1 with
    | error _ => simp [ht,hw,Except.bind] at he
    | ok q =>
      cases q with
      | none => simp [ht,hw,Except.bind] at he
      | some y =>
        simp only [ht,hw,Except.bind] at he
        exact pick_thin _ _ _ _ _ _ _ _ _ he

end Holant.Oracle.Traceback
