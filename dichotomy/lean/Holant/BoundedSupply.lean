import Holant.PowerBlocks

/-! Uniform interpolation from a fixed product of cyclic semigroups.
The generators are taken in the given monoid. This removes the need to
query inverses even when the monoid is infinite. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

variable {G D : Type} [Group G] [Fintype D] [DecidableEq D]
variable (R : G →* Matrix D D ℂ) (M : Submonoid G)

theorem bounded_powers (hg : ∀ x : G, x ∈ Subgroup.closure (M : Set G)) :
    ∃ A : Set G, Bounded R M A ∧ ∀ x ∈ M, ∃ n : ℕ, 0 < n ∧
      ∀ k : ℕ, point R ((x ^ n) ^ k) ∈ hull (point R '' A) := by
  have h := point_regular R
  obtain ⟨S,hs,hp,hm⟩ := maximal_piece (point R) (Bounded R M)
    ⟨{1},Bounded.single M.one_mem,eqs_singleton _ _⟩
  obtain ⟨a,ha⟩ := prime_nonempty _ hp
  let A := {z | ∃ x ∈ S, ∃ y ∈ ({a⁻¹} : Set G), x*y = z}
  have hA : Bounded R M A := hs.append (Bounded.generated (hg a⁻¹))
  refine ⟨A,hA,fun x hx => ?_⟩
  have step : ∀ T, Bounded R M T → ∀ x : G, Bounded R M ((fun y => x*y) '' T) :=
    fun _ hT x => hT.translate (Bounded.generated (hg x))
  have hU := (Bounded.pure hx).append hs
  have hp' := period_of_piece h step hp hm x
    ⟨_, fun _ ht => hU.mono ht, fun n y hy => ⟨x^n,Set.mem_range_self _,y,hy,rfl⟩⟩
  obtain ⟨n,hn,he⟩ := hp'
  refine ⟨n,hn,fun k => ?_⟩
  have hi (m : ℕ) : equations (point R) S ≤ equations (point R) ((fun y => (x^n)^m*y) '' S) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ht := (h.left (x^n)).transport ih
      rw [Set.image_image,he] at ht
      simpa only [pow_succ',mul_assoc] using ht
  have hh : (fun y => y*a⁻¹) '' S ⊆ A := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,_,rfl,rfl⟩
  have hir := (eqs_anti (point R) hh).trans ((h.right a⁻¹).transport (hi k))
  exact (eqs_le_iff (point R)).mp hir _ ⟨_,⟨a,ha,rfl⟩,mul_inv_cancel_right _ _⟩

variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

theorem bounded_open (h : DefinedOver R K) (hg : ∀ x : G, x ∈ Subgroup.closure (M : Set G)) :
    ∃ f : (D × D → ℂ) → ℂ, Regular f ∧ f (point R 1) ≠ 0 ∧
      Bounded R M {x | x ∈ M ∧ f (point R x) ≠ 0} := by
  obtain ⟨A,ha,hp⟩ := bounded_powers R M hg
  obtain ⟨t,ht⟩ := finite_layers (point R '' A)
  refine ⟨fun v => ∏ i : t, layerGate K i v,
    Regular.prod (fun _ => layerGate_regular _ _),
    Finset.prod_ne_zero_iff.mpr (fun _ _ => layerGate_one _ _ _),ha.close ?_⟩
  rintro x ⟨hx,hn⟩
  rw [ht]
  intro n hmem
  obtain ⟨r,hr,hx'⟩ := hp x hx
  have hne : layerGate K n (point R x) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hn) ⟨n,hmem⟩ (Finset.mem_univ _)
  exact layer_sample R x hr (layer_gate_separated R K h x hne hr) fun k =>
    hull_le_cone _ (hx' k)

theorem bounded_monoid (h : DefinedOver R K) (hg : ∀ x : G, x ∈ Subgroup.closure (M : Set G)) :
    Bounded R M (M : Set G) := by
  obtain ⟨f,hf,he,hb⟩ := bounded_open R M K h hg
  have hm (x : M) : ∃ y : M, f (point R (y.val*x.val)) ≠ 0 := by
    obtain ⟨_,⟨_,⟨k,rfl⟩,rfl⟩,hne⟩ :=
      hull_witness hf (positive_hull (point_regular R) x.val).1 he
    exact ⟨⟨x.val^k,M.pow_mem x.property k⟩,by simpa only [pow_succ] using hne⟩
  choose y hy using hm
  let g (x : M) (v : D × D → ℂ) := f (tab (R (y x) * mat v))
  have hr (x : M) : Regular (g x) := hf.comp (regular_left _)
  have hn (x : M) : g x (point R x) ≠ 0 := by
    simpa only [g,point,mat_tab,map_mul] using hy x
  obtain ⟨s,hs⟩ := dense_open_cover (fun x : M => point R x) g hr hn
  have hc (i : M) := hb.translate (Bounded.inverse (R := R) (y i).property)
  apply (Bounded.finite_union s _ hc).mono
  intro z hz
  obtain ⟨i,hi,hne⟩ := hs ⟨z,hz⟩
  refine ⟨i,hi,(y i).val*z,⟨M.mul_mem (y i).property hz,?_⟩,inv_mul_cancel_left _ _⟩
  simpa only [g,point,mat_tab,map_mul] using hne

theorem subtype_generation (M : Submonoid G) :
    ∀ x : Subgroup.closure (M : Set G),
      x ∈ Subgroup.closure ((M.comap (Subgroup.closure (M : Set G)).subtype) :
        Set (Subgroup.closure (M : Set G))) := by
  let H := Subgroup.closure (M : Set G)
  let N := Subgroup.closure ((M.comap H.subtype) : Set H)
  rintro ⟨x,hx⟩
  change (⟨x,hx⟩ : H) ∈ N
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (show (⟨x,Subgroup.subset_closure hx⟩ : H) ∈
      (M.comap H.subtype : Set H) from hx)
  | one => exact N.one_mem
  | mul x y _ _ h₁ h₂ => exact N.mul_mem h₁ h₂
  | inv x _ h => exact N.inv_mem h

theorem power_blocks (h : DefinedOver R K) : Bounded R M (M : Set G) := by
  let H := Subgroup.closure (M : Set G)
  let N := M.comap H.subtype
  let F := R.comp H.subtype
  have hf : DefinedOver F K := fun x => h x.val
  obtain ⟨l,hl,he⟩ := bounded_monoid F N K hf (subtype_generation M)
  refine ⟨l.map H.subtype,?_,fun x hx => ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact hl a ha
  have hb (w : List H) : ∀ y ∈ block w, H.subtype y ∈ block (w.map H.subtype) := by
    induction w with
    | nil =>
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      simp [block]
    | cons a w ih =>
      rintro _ ⟨k,y,hy,rfl⟩
      exact ⟨k,_,ih y hy,by rw [map_mul,map_pow]⟩
  apply cone_mono _ (he ⟨x,Subgroup.subset_closure hx⟩ hx)
  rintro _ ⟨y,hy,rfl⟩
  exact subset_cone _ ⟨_,hb l y hy,rfl⟩

end Holant.Interpolation
