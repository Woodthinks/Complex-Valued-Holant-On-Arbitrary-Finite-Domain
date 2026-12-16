import Holant.QuadraticPhase
import Holant.ClassicalSweep
import Mathlib.Tactic.Abel

/-!
# Short generators for cosets and character kernels

A color map whose fibers are cosets has at most e values. Starting at zero,
extend by all generators and keep one representative per value. The search
stabilizes within e rounds. This applies both to affine support equations
and to polar characters, with e the exponent bound in the latter case.

To generate the kernel, correct each old generator by its representative and
append corrections for sums of two representatives. This increases the list
length by at most (e+1)^2 at a step, even when the group is exponentially large.
-/

set_option autoImplicit false

namespace Holant.Quadratic

open Holant.ClassicalSum

variable {G C : Type} [AddCommGroup G]

/-- Induction on finite sums of the supplied generators, including the empty sum. -/
def Spans (L : List G) : Prop :=
  ∀ P : G → Prop, P 0 → (∀ g ∈ L, P g) → (∀ u v, P u → P v → P (u+v)) → ∀ g, P g

/-- A map whose fibers are cosets of the given subgroup. -/
structure Coloring (G C : Type) [AddCommGroup G] where
  color : G → C
  kernel : AddSubgroup G
  sub_mem_kernel : ∀ y z, y-z ∈ kernel ↔ color y = color z

namespace Coloring

variable (Q : Coloring G C)
variable (L : List G)

def Bounded (e : ℕ) : Prop :=
  ∀ s : Finset C, (∀ c ∈ s, ∃ y : G, Q.color y = c) → s.card ≤ e

theorem mem_kernel (y : G) : y ∈ Q.kernel ↔ Q.color y = Q.color 0 := by
  simpa only [sub_zero] using Q.sub_mem_kernel y 0

theorem compatible {u v y z : G} (h : Q.color u = Q.color v) (k : Q.color y = Q.color z) :
    Q.color (u+y) = Q.color (v+z) := by
  apply (Q.sub_mem_kernel _ _).mp
  rw [show u+y-(v+z) = (u-v)+(y-z) by abel]
  exact Q.kernel.add_mem ((Q.sub_mem_kernel _ _).mpr h) ((Q.sub_mem_kernel _ _).mpr k)

variable [DecidableEq C]

def extensions (R : List G) : List G :=
  R ++ R.flatMap fun y => L.map (y + ·)

def reps : ℕ → List G
  | 0 => [0]
  | k+1 => retain (Q.color) (extensions L (reps k))

def palette (k : ℕ) : Finset C := ((Q.reps L k).map (Q.color)).toFinset

theorem mem_palette {k : ℕ} {a : C} :
    a ∈ Q.palette L k ↔ ∃ y ∈ Q.reps L k, Q.color y = a := by
  simp only [palette,List.mem_toFinset,List.mem_map]

theorem palette_card (k : ℕ) : (Q.palette L k).card = (Q.reps L k).length := by
  have h : ((Q.reps L k).map (Q.color)).Nodup := by
    cases k with
    | zero => simp [reps]
    | succ k => exact retain_nodup (Q.color) _
  exact (List.toFinset_card_of_nodup h).trans (List.length_map _)

theorem reps_length {e : ℕ} (hb : Q.Bounded e) (k : ℕ) :
    (Q.reps L k).length ≤ e := by
  rw [← Q.palette_card]
  refine hb _ ?_
  intro a ha
  obtain ⟨y,_,hy⟩ := (Q.mem_palette L).mp ha
  exact ⟨y,hy⟩

theorem palette_extend {k : ℕ} {y : G} (hy : y ∈ extensions L (Q.reps L k)) :
    Q.color y ∈ Q.palette L (k+1) := by
  obtain ⟨z,hz,he⟩ := retain_color (Q.color) hy
  exact (Q.mem_palette L).mpr ⟨z,hz,he.symm⟩

theorem palette_mono : Monotone (Q.palette L) := by
  apply monotone_nat_of_le_succ
  intro k a ha
  obtain ⟨y,hy,rfl⟩ := (Q.mem_palette L).mp ha
  exact Q.palette_extend L (List.mem_append_left _ hy)

theorem palette_one (k : ℕ) : Q.color 0 ∈ Q.palette L k := by
  apply Q.palette_mono L (Nat.zero_le k)
  exact (Q.mem_palette L).mpr ⟨0,by simp [reps],rfl⟩

theorem palette_add {k : ℕ} {y g : G}
    (hy : Q.color y ∈ Q.palette L k) (hg : g ∈ L) :
    Q.color (y+g) ∈ Q.palette L (k+1) := by
  obtain ⟨z,hz,he⟩ := (Q.mem_palette L).mp hy
  rw [← Q.compatible he (rfl : Q.color g = Q.color g)]
  apply Q.palette_extend
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨z,hz,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)

theorem palette_fixed (hL : Spans L) {k : ℕ}
    (hs : Q.palette L (k+1) ⊆ Q.palette L k) (y : G) :
    Q.color y ∈ Q.palette L k := by
  let P := fun g : G => ∀ z : G, Q.color z ∈ Q.palette L k →
    Q.color (z+g) ∈ Q.palette L k
  have h : ∀ g, P g := by
    apply hL
    · intro z hz
      simpa only [add_zero] using hz
    · intro g hg z hz
      exact hs (Q.palette_add L hz hg)
    · intro u v hu hv z hz
      rw [← add_assoc]
      exact hv _ (hu _ hz)
  simpa only [zero_add] using h y 0 (Q.palette_one L k)

theorem saturation {e : ℕ} (hb : Q.Bounded e)
    (hL : Spans L) (y : G) : Q.color y ∈ Q.palette L e := by
  by_contra hm
  have h : ∀ k ≤ e, k + 1 ≤ (Q.palette L k).card := by
    intro k hk
    induction k with
    | zero => exact Finset.card_pos.mpr ⟨Q.color 0,Q.palette_one L 0⟩
    | succ k ih =>
      have lt : Q.palette L k ⊂ Q.palette L (k+1) :=
        ⟨Q.palette_mono L (Nat.le_succ k),fun hs =>
          hm (Q.palette_mono L (Nat.le_of_succ_le hk) (Q.palette_fixed L hL hs y))⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk))
        (Finset.card_lt_card lt))
  have g := h e le_rfl
  rw [Q.palette_card] at g
  exact (Nat.not_succ_le_self e) (g.trans (Q.reps_length L hb e))

theorem extensions_length (R : List G) :
    (extensions L R).length = R.length * (1+L.length) := by
  simp only [extensions,List.length_append,List.length_flatMap,List.length_map,
    List.map_const',List.sum_replicate_nat,Nat.mul_add,Nat.mul_one]

def representative (R : List G) (z : G) : G :=
  if Q.color z = Q.color 0 then 0
  else (R.find? fun r => decide (Q.color r = Q.color z)).getD 0

theorem representative_mem (R : List G) (z : G) : Q.representative R z ∈ 0 :: R := by
  unfold representative
  split
  · exact List.mem_cons_self
  · cases h : R.find? (fun r => decide (Q.color r = Q.color z)) with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h)

theorem representative_sound {R : List G}
    (hs : ∀ z, ∃ a ∈ R, Q.color a = Q.color z) (z : G) :
    Q.color (Q.representative R z) = Q.color z := by
  unfold representative
  split
  · symm; assumption
  · cases h : R.find? (fun r => decide (Q.color r = Q.color z)) with
    | none =>
      obtain ⟨a,ha,he⟩ := hs z
      exact False.elim ((List.find?_eq_none.mp h) a ha (decide_eq_true he))
    | some a => simpa only [decide_eq_true_eq,Option.getD_some] using List.find?_some h

theorem representative_eq {R : List G} {u v : G} (h : Q.color u = Q.color v) :
    Q.representative R u = Q.representative R v := by
  unfold representative
  simp only [h]

variable {R : List G} (hs : ∀ z, ∃ a ∈ R, Q.color a = Q.color z)

/-- The projection into the kernel with a representative correction. -/
def normalize (z : G) : Q.kernel :=
  ⟨z - Q.representative R z,
    (Q.sub_mem_kernel _ _).mpr (Q.representative_sound hs z).symm⟩

theorem normalize_id (z : Q.kernel) : Q.normalize hs z = z := by
  apply Subtype.ext
  have h : Q.color z = Q.color 0 := (Q.mem_kernel _).mp z.property
  change (z : G) - Q.representative R z = z
  simp only [representative,h,↓reduceIte,sub_zero]

theorem normalize_add (u v : G) :
    Q.normalize hs (u+v) = Q.normalize hs u + Q.normalize hs v +
      Q.normalize hs (Q.representative R u + Q.representative R v) := by
  have he : Q.color (u+v) = Q.color (Q.representative R u + Q.representative R v) := by
    exact Q.compatible (Q.representative_sound hs u).symm (Q.representative_sound hs v).symm
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, normalize]
  rw [Q.representative_eq he]
  abel

def candidates (R : List G) : List G :=
  L ++ (0 :: R).flatMap fun a => (0 :: R).map (a + ·)

def generators : List (Q.kernel) := (candidates L R).map (Q.normalize hs)

theorem generators_length :
    (Q.generators L hs).length = L.length + (R.length + 1)^2 := by
  simp only [generators,candidates,List.length_map,List.length_append,List.length_flatMap,
    List.map_const',List.sum_replicate_nat,List.length_cons,pow_two]

theorem generators_span (hL : Spans L) : Spans (Q.generators L hs) := by
  intro P h0 hgen hadd z
  have h : ∀ u, P (Q.normalize hs u) := by
    apply hL
    · simpa only [AddSubgroup.coe_zero] using
        (show P (Q.normalize hs ((0 : Q.kernel) : G)) by rw [Q.normalize_id hs]; exact h0)
    · intro g hg
      exact hgen _ (List.mem_map.mpr ⟨g,List.mem_append_left _ hg,rfl⟩)
    · intro u v hu hv
      rw [Q.normalize_add hs]
      refine hadd _ _ (hadd _ _ hu hv) (hgen _ ?_)
      refine List.mem_map.mpr ⟨_,List.mem_append_right _ ?_,rfl⟩
      exact List.mem_flatMap.mpr ⟨_,Q.representative_mem R u,
        List.mem_map.mpr ⟨_,Q.representative_mem R v,rfl⟩⟩
  simpa only [Q.normalize_id hs] using h z


/-- Compute the order of the smaller group by an exact division.
The bijection is used only in the proof of the arithmetic formula. -/
theorem kernel_card [Fintype G] [Fintype (Q.kernel)] {e : ℕ}
    (hb : Q.Bounded e) (hL : Spans L) :
    Fintype.card G / (Q.reps L e).length = Fintype.card (Q.kernel) := by
  let A := Q.palette L e
  have hall : ∀ a : A, ∃ z, Q.color z = a.val := by
    intro a
    obtain ⟨z,_,hz⟩ := (Q.mem_palette L).mp a.property
    exact ⟨z,hz⟩
  choose f hf using hall
  let c : G → A := fun z => ⟨Q.color z,Q.saturation L hb hL z⟩
  let E : G ≃ (Q.kernel × A) := {
    toFun := fun z => (⟨z-f (c z),(Q.sub_mem_kernel _ _).mpr (hf (c z)).symm⟩, c z)
    invFun := fun b => b.1.val + f b.2
    left_inv := fun z => sub_add_cancel _ _
    right_inv := by
      rintro ⟨w,a⟩
      have heq : c (w.val + f a) = a := by
        apply Subtype.ext
        change Q.color (w.val + f a) = a.val
        rw [Q.compatible ((Q.mem_kernel _).mp w.property) (rfl : Q.color (f a) = _),zero_add,hf]
      refine Prod.ext (Subtype.ext ?_) heq
      change w.val + f a - f (c (w.val + f a)) = w.val
      rw [heq,add_sub_cancel_right]
  }
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨Q.color 0,Q.palette_one L e⟩
  rw [Fintype.card_congr E,Fintype.card_prod,Fintype.card_coe,← Q.palette_card]
  exact Nat.mul_div_cancel _ hpos

theorem cover {e : ℕ} (hb : Q.Bounded e) (hL : Spans L) :
    ∀ z, ∃ a ∈ Q.reps L e, Q.color a = Q.color z :=
  fun z => (Q.mem_palette L).mp (Q.saturation L hb hL z)

end Coloring

namespace Phase

variable {K : Type} [Field K] (Q : Phase G K) (x : G)

abbrev cut : Coloring G K where
  color := Q.pair x
  kernel := Q.kernel x
  sub_mem_kernel := Q.sub_mem_kernel x

theorem cut_bound {e : ℕ} (he : 0 < e) (hb : ∀ z : G, e • z = 0) :
    (Q.cut x).Bounded e := by
  classical
  intro s hd
  have hs : s ⊆ Polynomial.nthRootsFinset e (1:K) := by
    intro a ha
    obtain ⟨y,rfl⟩ := hd a ha
    change Q.pair x y ∈ _
    rw [Polynomial.mem_nthRootsFinset he,← Q.pair_nsmul,hb,Q.pair_zero]
  rw [Polynomial.nthRootsFinset_def] at hs
  exact (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le (Polynomial.nthRoots e (1:K))).trans
      (Polynomial.card_nthRoots e (1:K)))

end Phase

end Holant.Quadratic
