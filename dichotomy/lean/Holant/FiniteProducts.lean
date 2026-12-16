import Holant.BoundedSupply

/-! Fixed products of powers for an arbitrary family of invertible complex
matrices over a common number field. The resulting list uses products of
members of the family, with neither inverses nor linear combinations. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]

def products {W : Type} [Monoid W] : List W → Set W
  | [] => {1}
  | a :: l => {x | ∃ n : ℕ, ∃ y ∈ products l, a^n*y = x}

theorem product_of_block (R : G →* Matrix D D ℂ) {l : List G} {x : G} (hx : x ∈ block l) :
    R x ∈ products (l.map R) := by
  induction l generalizing x with
  | nil =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    simp [products]
  | cons a l ih =>
    obtain ⟨k,y,hy,rfl⟩ := hx
    exact ⟨k,R y,ih hy,by rw [map_mul,map_pow]⟩

variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

def embed : (Matrix D D K)ˣ →* Matrix D D ℂ :=
  (algebraMap K ℂ).mapMatrix.toMonoidHom.comp (Units.coeHom _)

def Over (K : Type) [Field K] [Algebra K ℂ] (S : Set (Matrix D D ℂ)) : Prop :=
  ∀ x ∈ S, ∃ A : Matrix D D K, A.map (algebraMap K ℂ) = x

omit [FiniteDimensional ℚ K] [CharZero K] in
theorem unit_preimage {x : Matrix D D ℂ} (hu : IsUnit x)
    (h : ∃ A : Matrix D D K, A.map (algebraMap K ℂ) = x) :
    ∃ g : (Matrix D D K)ˣ, embed K g = x := by
  obtain ⟨A,rfl⟩ := h
  have he := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have ha : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det A).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have e : (A.map (algebraMap K ℂ)).det = 0 := by
      rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hz,map_zero]
    exact he.ne_zero e
  exact ⟨ha.unit,rfl⟩

theorem matrix_blocks {S : Set (Matrix D D ℂ)} (hs : Over K S) (hu : ∀ x ∈ S, IsUnit x) :
    ∃ l : List (Matrix D D ℂ), (∀ x ∈ l, x ∈ Submonoid.closure S) ∧
      cone (tab '' S) ⊆ cone (tab '' products l) := by
  let H := (Submonoid.closure S).comap (embed (D := D) K)
  have he : DefinedOver (embed (D := D) K) K := fun g => ⟨g.val,rfl⟩
  obtain ⟨l,hl,h⟩ := power_blocks _ H K he
  refine ⟨l.map (embed K),?_,cone_mono ?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hl x hx
  · rintro _ ⟨A,hA,rfl⟩
    obtain ⟨g,rfl⟩ := unit_preimage K (hu A hA) (hs A hA)
    have hg : g ∈ H := Submonoid.subset_closure hA
    apply cone_mono _ (h g hg)
    rintro _ ⟨x,hx,rfl⟩
    exact subset_cone _ ⟨_,product_of_block _ hx,rfl⟩

theorem invertible_part (S : Set (Matrix D D ℂ)) {X : Matrix D D ℂ}
    (hx : tab X ∈ cone (tab '' S)) (hu : IsUnit X) :
    tab X ∈ cone (tab '' {A ∈ S | IsUnit A}) := by
  have reg : Regular (fun v : D × D → ℂ => (mat v).det) :=
    Regular.det fun i j => Regular.var (i,j)
  have sc : ∀ v : D × D → ℂ, ∀ a : ℂ, (mat v).det = 0 → (mat (a • v)).det = 0 := by
    intro v a he
    change (a • mat v).det = 0
    rw [Matrix.det_smul,he,mul_zero]
  have hne : (mat (tab X)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  apply cone_mono _ (cone_restrict reg hx sc hne)
  rintro _ ⟨⟨A,hA,rfl⟩,ha⟩
  exact subset_cone _ ⟨A,⟨hA,(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)⟩,rfl⟩

theorem invertible_blocks {S : Set (Matrix D D ℂ)} (hs : Over K S) :
    ∃ l : List (Matrix D D ℂ), (∀ x ∈ l, x ∈ Submonoid.closure {A ∈ S | IsUnit A}) ∧
      ∀ X : Matrix D D ℂ, IsUnit X → tab X ∈ cone (tab '' S) → tab X ∈ cone (tab '' products l) := by
  obtain ⟨l,hl,he⟩ := matrix_blocks K (S := {A ∈ S | IsUnit A})
    (fun x hx => hs x hx.1) (fun _ h => h.2)
  exact ⟨l,hl,fun _ hu hx => he (invertible_part S hx hu)⟩

end Holant.Interpolation
