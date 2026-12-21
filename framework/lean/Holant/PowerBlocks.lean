import Holant.PositiveHull

/-! A bounded number of positive power blocks. Word order and the base
of every power are fixed independently of the degree of substitution.
Only the natural exponents vary. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]
variable {R : G →* Matrix D D ℂ} {M : Submonoid G}

def block : List G → Set G
  | [] => {1}
  | a :: l => {x | ∃ n : ℕ, ∃ y ∈ block l, a^n*y = x}

theorem block_one (l : List G) : 1 ∈ block l := by
  induction l with
  | nil => exact Set.mem_singleton _
  | cons _ _ ih => exact ⟨0,1,ih,by simp⟩

theorem block_append (l r : List G) {x y : G} (hx : x ∈ block l) (hy : y ∈ block r) :
    x*y ∈ block (l++r) := by
  induction l generalizing x with
  | nil => obtain rfl := (Set.mem_singleton_iff.mp hx); simpa
  | cons a l ih =>
    obtain ⟨n,z,hz,rfl⟩ := hx
    exact ⟨n,_,ih hz,(mul_assoc _ _ _).symm⟩

theorem block_left (l r : List G) : block l ⊆ block (l++r) := by
  intro x hx
  simpa only [mul_one] using block_append l r hx (block_one r)

theorem block_right (l r : List G) : block r ⊆ block (l++r) := by
  intro x hx
  simpa only [one_mul] using block_append l r (block_one l) hx

theorem block_mem {l : List G} (hl : ∀ x ∈ l, x ∈ M) {x : G} (hx : x ∈ block l) : x ∈ M := by
  induction l generalizing x with
  | nil => obtain rfl := Set.mem_singleton_iff.mp hx; exact M.one_mem
  | cons a l ih =>
    obtain ⟨n,z,hz,rfl⟩ := hx
    exact M.mul_mem (M.pow_mem (hl a List.mem_cons_self) n)
      (ih (fun _ hw => hl _ (List.mem_cons_of_mem _ hw)) hz)

def Bounded (R : G →* Matrix D D ℂ) (M : Submonoid G) (S : Set G) : Prop :=
  ∃ l : List G, (∀ x ∈ l, x ∈ M) ∧ ∀ g ∈ S, point R g ∈ cone (point R '' block l)

namespace Bounded

variable {S T : Set G} {x : G}

theorem mono (h : Bounded R M S) (hsub : T ⊆ S) : Bounded R M T := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨l,hl,fun _ hx => he _ (hsub hx)⟩

theorem close (h : Bounded R M S)
    (hsub : ∀ x ∈ T, point R x ∈ cone (point R '' S)) : Bounded R M T := by
  obtain ⟨l,hl,he⟩ := h
  refine ⟨l,hl,fun x hx => cone_mono ?_ (hsub x hx)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact he y hy

theorem append (h : Bounded R M S) (k : Bounded R M T) :
    Bounded R M {z | ∃ x ∈ S, ∃ y ∈ T, x*y = z} := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨r,hr,hf⟩ := k
  refine ⟨l++r,fun x hx => (List.mem_append.mp hx).elim (hl x) (hr x),?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact point_mul_cone R (he x hx) (hf y hy) fun _ h₁ _ h₂ => block_append l r h₁ h₂

theorem union (h : Bounded R M S) (k : Bounded R M T) : Bounded R M (S ∪ T) := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨r,hr,hf⟩ := k
  refine ⟨l++r,fun x hx => (List.mem_append.mp hx).elim (hl x) (hr x),?_⟩
  rintro x (hx|hx)
  · exact cone_mono ((Set.image_mono (block_left l r)).trans (subset_cone _)) (he x hx)
  · exact cone_mono ((Set.image_mono (block_right l r)).trans (subset_cone _)) (hf x hx)

theorem pure (hx : x ∈ M) : Bounded R M (Set.range (fun n : ℕ => x^n)) := by
  refine ⟨[x],by simpa using hx,?_⟩
  rintro _ ⟨n,rfl⟩
  exact subset_cone _ ⟨_,⟨n,1,block_one _,mul_one _⟩,rfl⟩

theorem single (hx : x ∈ M) : Bounded R M {x} :=
  (pure hx).mono (Set.singleton_subset_iff.mpr ⟨1,pow_one x⟩)

theorem inverse (hx : x ∈ M) : Bounded R M {x⁻¹} := by
  refine ⟨[x],by simpa using hx,?_⟩
  rintro _ (rfl : _ = _)
  apply hull_le_cone
  apply hull_mono _ (positive_hull (point_regular R) x).2
  apply Set.image_mono
  rintro _ ⟨n,rfl⟩
  exact ⟨n+1,1,block_one _,mul_one _⟩

theorem generated (hx : x ∈ Subgroup.closure (M : Set G)) : Bounded R M {x} := by
  induction hx using Subgroup.closure_induction_left with
  | one => exact single M.one_mem
  | mul_left a ha b _ ih =>
    exact ((single ha).append ih).mono (Set.singleton_subset_iff.mpr ⟨_,rfl,_,rfl,rfl⟩)
  | inv_mul_cancel a ha b _ ih =>
    exact ((inverse ha).append ih).mono (Set.singleton_subset_iff.mpr ⟨_,rfl,_,rfl,rfl⟩)

theorem translate (h : Bounded R M S) (hx : Bounded R M {x}) :
    Bounded R M ((fun y => x*y) '' S) := by
  apply (hx.append h).mono
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨x,rfl,y,hy,rfl⟩

theorem finite_union {A : Type} (s : Finset A) (f : A → Set G)
    (h : ∀ i, Bounded R M (f i)) : Bounded R M {z | ∃ i ∈ s, z ∈ f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (single M.one_mem).mono (by simp)
  | @insert i s _ ih =>
    apply ((h i).union ih).mono
    rintro z ⟨j,hj,hz⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact .inl hz
    · exact .inr ⟨j,hj,hz⟩

end Bounded
end Holant.Interpolation
