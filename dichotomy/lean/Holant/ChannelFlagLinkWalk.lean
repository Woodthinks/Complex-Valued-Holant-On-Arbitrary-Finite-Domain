import Holant.ChannelFlagLinkSplit

/-!
# Application to frame changes and pure pairs

Only the generating links are tested in the moving frames. Zero total
weights on both sides imply the inverse inequalities. A bound on the
original projective paths suffices in every choice of moving frames.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

abbrev Edges (K : Type) [Field K] (X : J → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :=
  ∀ i j, Map K (X i) (X j) → Prop

inductive Walk (E : Edges K X) : ∀ i j, Map K (X i) (X j) → Prop where
  | one (i) : Walk E i i (Map.refl K (X i))
  | step (i j A) : E i j A → Walk E i j A
  | reverse {i j A} : Walk E i j A → Walk E j i A.inv
  | product {i j k A B} : Walk E i j A → Walk E j k B → Walk E i k (B.comp A)

def paths (E : Edges K X) : Network K X :=
  ⟨Walk E,Walk.one,Walk.reverse,Walk.product⟩

variable {E : Edges K X} {w : ∀ i, X i → ℝ}
    {i j : J} {A : Map K (X i) (X j)}

theorem walk_filtered (h : ∀ i j A, E i j A → Filtered (w i) (w j) A)
    (hw : Walk E i j A) : Filtered (w i) (w j) A := by
  induction hw with
  | one i => exact ⟨(near_one _).1,(near_one _).1⟩
  | step i j A e => exact h _ _ _ e
  | reverse _ ih => exact ⟨ih.2,ih.1⟩
  | product _ _ ih₁ ih₂ => exact ih₂.comp ih₁

variable (g : ∀ i, (Matrix (X i) (X i) K)ˣ)

def twist (A : Map K (X i) (X j)) : Map K (X i) (X j) where
  val := (g j).val * A.val * (g i).inv
  back := (g i).val * A.back * (g j).inv
  val_back := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (g i).inv,
      ← Matrix.mul_assoc (g i).inv,(g i).inv_val,Matrix.one_mul,← Matrix.mul_assoc A.val,
      A.val_back,Matrix.one_mul,(g j).val_inv]
  back_val := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (g j).inv,
      ← Matrix.mul_assoc (g j).inv,(g j).inv_val,Matrix.one_mul,← Matrix.mul_assoc A.back,
      A.back_val,Matrix.one_mul,(g i).val_inv]

def reframe (E : Edges K X) : Edges K X :=
  fun i j B => ∃ A, E i j A ∧ twist g A = B

theorem map_eq {B : Map K (X i) (X j)} (h : A.val = B.val) : A = B := by
  have hb : A.back = B.back := by
    calc
      _ = A.back * (B.val * B.back) := by rw [B.val_back,Matrix.mul_one]
      _ = _ := by rw [← h,← Matrix.mul_assoc,A.back_val,Matrix.one_mul]
  cases A; cases B; simp_all

theorem twist_walk (h : Walk (reframe g E) i j A) :
    ∃ B, Walk E i j B ∧ twist g B = A := by
  induction h with
  | one i =>
    refine ⟨_,Walk.one i,map_eq ?_⟩
    simp [twist,Map.refl]
  | step i j B h =>
    obtain ⟨A,ha,rfl⟩ := h
    exact ⟨_,Walk.step _ _ _ ha,rfl⟩
  | reverse _ ih =>
    obtain ⟨B,hB,rfl⟩ := ih
    exact ⟨_,hB.reverse,rfl⟩
  | @product i j k _ _ _ _ ih₁ ih₂ =>
    obtain ⟨B,hB,rfl⟩ := ih₁
    obtain ⟨C,hC,rfl⟩ := ih₂
    refine ⟨_,hB.product hC,map_eq ?_⟩
    simp only [twist,Map.comp]
    rw [Matrix.mul_assoc _ (g j).inv,← Matrix.mul_assoc (g j).inv,
      ← Matrix.mul_assoc (g j).inv,(g j).inv_val,Matrix.one_mul]
    simp only [Matrix.mul_assoc]

theorem twist_limited {b : ℕ} (h : (paths E).Limited b) : (paths (reframe g E)).Limited b := by
  intro i j
  obtain ⟨s,hs,he⟩ := h i j
  refine ⟨s.image (twist g),card_image_le.trans hs,fun B hb => ?_⟩
  obtain ⟨A,ha,rfl⟩ := twist_walk g hb
  obtain ⟨M,hm,c,e⟩ := he _ ha
  refine ⟨_,mem_image_of_mem _ hm,c,?_⟩
  simp only [twist,e,Matrix.mul_smul,Matrix.smul_mul]

theorem split_pairs {b : ℕ} (h : (paths E).Limited b) (hp : b < ringChar K)
    (hc : ∀ i, ∑ j, w i j = 0)
    (hs : ∀ i j A, E i j A → Down (w i) (w j) (twist g A).val) :
    ∃ B : ∀ i, (Matrix (X i) (X i) K)ˣ,
      (∀ i, Triangular.Iso (w i) (w i) (B i)) ∧
      ∀ i j A, E i j A → ∀ k l,
        (twist (fun i => B i * g i) A).val k l ≠ 0 → w j k = w i l := by
  have he : (paths (reframe g E)).Compatible w := by
    intro i j M ht
    refine walk_filtered (E := reframe g E) ?_ ht
    rintro i j _ ⟨A,ha,rfl⟩
    exact (twist g A).filtered (hs i j _ ha) ((hc j).trans (hc i).symm)
  obtain ⟨B,hB,hf⟩ := Network.common_splitting (twist_limited g h) hp he
  refine ⟨B,hB,fun i j A hA k l hkl => ?_⟩
  have e := hf i j (twist g A) (Walk.step _ _ _ ⟨_,hA,rfl⟩)
  have e' : (twist (fun i => B i * g i) A).val = grade (w i) (w j) (twist g A).val := by
    rw [← e]
    simp [twist,Matrix.mul_assoc]
  by_contra hn
  simp [e',grade,hn] at hkl


end Link
end Holant.Channel.Filtration