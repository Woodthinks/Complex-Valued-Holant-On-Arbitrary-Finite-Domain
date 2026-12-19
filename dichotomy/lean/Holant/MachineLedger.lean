import Holant.MachinePredictions

/-!
# Size of the sharing representation

There is at most one layer per processed pin, with at most one retained
trial per fork key. Each trial stores at most one link per sort.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback

namespace Traceback
variable {ι : Type} {D : ι → Type}

def Small (is : List ι) (k m : ℕ) (b : Bank D) : Prop :=
  b.length ≤ is.length + 1 ∧ ∀ v ∈ b, v.1.Sublist is ∧ v.2.length ≤ m ∧
    ∀ g ∈ v.2, Thin k m g

theorem Small.mono {is : List ι} {k m : ℕ} {b : Bank D} (h : Small is k m b) (i : ι) :
    Small (i :: is) k m b :=
  ⟨h.1.trans (by simp),fun v hv => ⟨((h.2 v hv).1.cons i),(h.2 v hv).2⟩⟩

theorem batch_elim {A B C : Type} {f : A → Except C (Option B)} {xs : List A}
    {ys : List (Option B)} (h : Learning.batch f xs = .ok ys) (u : B)
    (hu : u ∈ ys.filterMap id) : ∃ a ∈ xs, f a = .ok (some u) := by
  induction xs generalizing ys with
  | nil => cases h; contradiction
  | cons x xs ih =>
    rw [Learning.batch] at h
    cases he : f x with
    | error _ => simp [he,Except.bind] at h
    | ok y =>
      cases hw : Learning.batch f xs with
      | error _ => simp [he,hw,Except.bind] at h
      | ok w =>
        simp only [he,hw,Except.bind,Except.ok.injEq] at h
        subst ys
        obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hu
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨x,List.mem_cons_self,he.trans (congrArg Except.ok hz')⟩
        · obtain ⟨a,ha,eq⟩ := ih hw (List.mem_filterMap.mpr ⟨z,hz,hz'⟩)
          exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (o : OrderOf ι) (test : Row D → Bool) (p : Pins D) (ks : List (Key D))

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem Small.count {is : List ι} {k m : ℕ} {b : Bank D} (h : Small is k m b) :
    (devices test p b).length ≤ m := by
  cases b with
  | nil => exact Nat.zero_le _
  | cons v bs =>
    have e := (h.2 v List.mem_cons_self).2.1
    cases v
    simpa [devices] using e

theorem pin_small {m : ℕ} (hm : ks.length ≤ m) {v w : State D} {is : List ι}
    (h : Small is (Fintype.card ι) m v.2) {l : ι} {a : D l}
    (hw : pin o test p ks v is l a = .ok w) : Small (l :: is) (Fintype.card ι) m w.2 := by
  let t := Learning.pinCheck test p is
  let b := snapshot test p v
  change ((initialRow o t b l a).bind fun q =>
    (Learning.batch (trial o t b l a) ks).bind fun gs =>
      .ok (q,(is,gs.filterMap id)::v.2)) = .ok w at hw
  cases he : initialRow o t b l a with
  | error _ => simp [he,Except.bind] at hw
  | ok q =>
    cases hz : Learning.batch (trial o t b l a) ks with
    | error _ => simp [he,hz,Except.bind] at hw
    | ok gs =>
      simp only [he,hz,Except.bind,Except.ok.injEq] at hw
      subst w
      refine ⟨Nat.succ_le_succ h.1,?_⟩
      intro v' hv
      rcases List.mem_cons.mp hv with rfl|hv
      · refine ⟨(List.Sublist.refl _).cons _,(List.length_filterMap_le _ _).trans
          ((batch_length hz).le.trans hm),?_⟩
        intro g hg
        obtain ⟨k,_,hk⟩ := batch_elim hz g hg
        exact (trial_thin _ _ _ _ _ _ hk).mono le_rfl (h.count test p)
      · exact (h.mono l).2 v' hv

theorem process_small (b : Certificate D) (is : List ι) {v : State D}
    (hv : process o test p ks b is = .ok v) :
    Small is (Fintype.card ι) (b.maps.length+ks.length) v.2 := by
  induction is generalizing v with
  | nil =>
    cases hv
    refine ⟨le_rfl,?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨.refl _,by simp,?_⟩
    intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact start_thin _ _ _
  | cons i is ih =>
    rw [process] at hv
    cases he : process o test p ks b is with
    | error _ => simp [he,Except.bind] at hv
    | ok w =>
      cases hp : p i with
      | none =>
        simp only [he,hp,Except.bind,Except.ok.injEq] at hv
        subst v
        exact (ih he).mono i
      | some a =>
        simp only [he,hp,Except.bind] at hv
        exact pin_small _ _ _ _ (by omega) (ih he) hv

end Traceback
namespace Schema
variable (S : Schema)

def ledgerSize (d m : ℕ) (is : List S.I) :=
  fieldSize (S.span d + 1)
    (recordsSize (is.length+1) (fieldSize (Tape.array S.name is).length
      (recordsSize m (S.trailSize d m))))

theorem ledger_bound {v : State S.D} {is : List S.I} {m d : ℕ}
    (h : S.width d) (hs : Small is (Fintype.card S.I) m v.2) :
    (S.ledger v).length ≤ S.ledgerSize d m is := by
  rw [ledger,Tape.pair,push_length,ledgerSize,fieldSize]
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    cases v.1 with
    | none => exact Nat.zero_le _
    | some t => exact Nat.succ_le_succ (S.row_bound h t)
  · apply Tape.array_bound _ _ hs.1
    intro q hq
    obtain ⟨hi,hk,hg⟩ := hs.2 q hq
    rw [layer,Tape.pair,push_length,fieldSize]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Tape.array_mono _ hi)) _)
      (Tape.array_bound _ _ hk (fun _ ht => S.trail_bound h (hg _ ht)))

end Schema
end Holant.Oracle
