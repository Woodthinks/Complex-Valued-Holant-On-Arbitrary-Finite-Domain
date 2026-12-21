import Framework.Partition

/-! Disjoint binary factors carrying matrices from a transpose-closed monoid. A domain of occupied pins lets contractions act before the remaining boundary is renumbered. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Paths
open Matrix

variable {D B A : Type} [Fintype D] [DecidableEq D]

abbrev Family (D : Type) [Fintype D] [DecidableEq D] := Submonoid (Matrix D D ℂ)

def Reversible (S : Family D) := ∀ M ∈ S, Mᵀ ∈ S

inductive Tile (S : Family D) {B : Type} : Set B → ((B → D) → ℂ) → Prop
  | const (a : ℂ) : Tile S ∅ (fun _ => a)
  | link {C : Set B} {f : (B → D) → ℂ} {i j : B} {M : Matrix D D ℂ}
      (d : i ≠ j) (u : i ∉ C) (v : j ∉ C) (m : M ∈ S) (rest : Tile S C f) :
      Tile S (insert i (insert j C)) (fun x => M (x i) (x j)*f x)

variable {S : Family D} {C E : Set B} {f g : (B → D) → ℂ}
namespace Tile

theorem scale (h : Tile S C f) (a : ℂ) : Tile S C (fun x => a*f x) := by
  induction h with
  | const b => exact .const _
  | @link C f i j M d u v m _ ih =>
    simp_rw [← mul_assoc a, mul_comm a (M _ _), mul_assoc]
    exact .link d u v m ih

theorem rename (h : Tile S C f) {p : B → A} (inj : Function.Injective p) :
    Tile S (p '' C) (fun x => f (x ∘ p)) := by
  induction h with
  | const b => rw [Set.image_empty]; exact .const _
  | @link C f i j M d u v m _ ih =>
    rw [Set.image_insert_eq,Set.image_insert_eq]
    exact .link (inj.ne d) (by simpa [inj.eq_iff] using u)
      (by simpa [inj.eq_iff] using v) m ih

theorem restrict (h : Tile S C f) {p : A → B} (inj : Function.Injective p)
    (sub : C ⊆ Set.range p) :
    ∃ g : (A → D) → ℂ, Tile S (p ⁻¹' C) g ∧ ∀ x, f x=g (x ∘ p) := by
  induction h with
  | const t => exact ⟨_,.const t,fun _ => rfl⟩
  | @link C f i j M d u v m _ ih =>
    obtain ⟨a,rfl⟩ := sub (Set.mem_insert i _)
    obtain ⟨b,rfl⟩ := sub (Set.mem_insert_of_mem (p a) (Set.mem_insert j C))
    obtain ⟨g,hs,e⟩ := ih (fun _ w => sub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ w)))
    have pp : p ⁻¹' insert (p a) (insert (p b) C) = insert a (insert b (p ⁻¹' C)) := by
      ext; simp [inj.eq_iff]
    rw [pp]
    exact ⟨_,.link (ne_of_apply_ne _ d) u v m hs,fun x => congrArg (_ * ·) (e x)⟩

theorem times (h : Tile S C f) (k : Tile S E g) (d : Disjoint C E) :
    Tile S (C ∪ E) (fun x => f x*g x) := by
  induction h with
  | const a => rw [Set.empty_union]; exact k.scale a
  | @link C f i j M n u v m _ ih =>
    simp only [Set.disjoint_insert_left] at d
    rw [Set.insert_union,Set.insert_union]
    simp_rw [mul_assoc]
    exact .link n (fun w => w.elim u d.1) (fun w => w.elim v d.2.1) m (ih d.2.2)

theorem unchanged (h : Tile S C f) {x y} (a : Set.EqOn x y C) : f x=f y := by
  induction h with
  | const b => rfl
  | @link C f i j M d u v m _ ih =>
    change M (x i) (x j) * f x=M (y i) (y j) * f y
    rw [a (Set.mem_insert i _),a (Set.mem_insert_of_mem i (Set.mem_insert j C))]
    exact congrArg (_ * ·) (ih (fun _ k => a (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ k))))

end Tile

end Holant.Framework.Paths
