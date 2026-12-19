import Holant.ChannelFlagActive

/-!
# The region of quantitative degenerations

The linear tests are evaluated over the algebraic closure K and the
coordinates of the flag complex are over a finite field L. Adapted
frames yield the same test on overlaps.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers

variable {L : Type} [Field L]


abbrev Axis (L D : Type) [Field L] := Basis D L (D → L)
abbrev Point (L C D : Type) [Field L] := Tuple L (fun _ : C => D → L)
abbrev Chart (L C D : Type) [Field L] := C → Axis L D

def changeOf (b : Chart L C D) : Group L C D := fun c => Fiber.transition (Pi.basisFun L D) (b c)

def fitted (x : Point L C D) (b : Chart L C D) := ∀ c, Adapted (x c) (b c)

def reading (x : Point L C D) (b : Chart L C D) : C → D → ℝ := fun c i => (x c).ht (b c i)

def patch (φ : L →+* K) (n : ℕ) (S : Set (Tensor K C D)) (f : Tensor K C D)
    (r : ℝ) : Set (Point L C D) :=
  {x | ∃ b, fitted x b ∧ Active n S (act (extend φ (changeOf b)) f) (reading x b) r}

variable {φ : L →+* K} {n : ℕ} {S : Set (Tensor K C D)} {f : Tensor K C D} {r : ℝ}
    {x y z : Point L C D} {b : Chart L C D}

omit [Fintype C] [DecidableEq C] in
theorem extend_filtered {u v : C → D → ℝ} {g : Group L C D} (h : Filtered u v g)
    (φ : L →+* K) : Filtered u v (extend φ g) := by
  intro c
  constructor
  · intro i j he
    change φ ((g c).val i j) ≠ 0 at he
    exact (h c).1 i j (fun e => he (by rw [e,map_zero]))
  · intro i j he
    change φ ((g c).inv i j) ≠ 0 at he
    exact (h c).2 i j (fun e => he (by rw [e,map_zero]))

omit [Fintype C] [DecidableEq C] in
theorem extend_mul (φ : L →+* K) (g h : Group L C D) : extend φ (g*h) = extend φ g * extend φ h := by
  funext c
  exact map_mul (Units.map φ.mapMatrix.toMonoidHom) (g c) (h c)

theorem patch_iff (hx : fitted x b) :
    x ∈ patch φ n S f r ↔ Active n S (act (extend φ (changeOf b)) f) (reading x b) r := by
  refine ⟨?_,fun h => ⟨b,hx,h⟩⟩
  rintro ⟨d,hd,h⟩
  let g := fun c => Fiber.transition (d c) (b c)
  have he : changeOf b = g * changeOf d := funext fun c => Triangular.composite _ _ _
  have hg : Filtered (reading x d) (reading x b) g := by
    intro c
    exact ⟨fun i j h => hx c _ _ h,fun i j h => hd c _ _ h⟩
  rw [he,extend_mul,act_mul]
  exact h.act_le (extend_filtered hg φ)

omit [Fintype C] [DecidableEq C] [DecidableEq D] in
theorem joint {x y z : Flag L (D → L)} {t : ℝ} (h : Between x y z t) :
    ∃ b : Axis L D, Adapted x b ∧ Adapted y b ∧ Adapted z b ∧
      ∀ i, z.ht (b i) = (1-t)*x.ht (b i) + t*y.ht (b i) := by
  obtain ⟨b,hx,hy,hz,e⟩ := h
  let q : D ≃ Index L (D → L) := Fintype.equivFinOfCardEq (Module.finrank_pi L).symm
  have liftA {w : Flag L (D → L)} (ha : Adapted w b) : Adapted w (b.reindex q.symm) := by
    intro v i hi
    rw [Basis.repr_reindex_apply] at hi
    rw [Basis.reindex_apply]
    exact ha _ _ hi
  exact ⟨b.reindex q.symm,liftA hx,liftA hy,liftA hz,fun i => by rw [Basis.reindex_apply]; exact e _⟩

variable [Finite L]

omit [Fintype C] [DecidableEq C] [DecidableEq D] in
theorem adapted_pair (x y : Flag L (D → L)) :
    ∃ b : Axis L D, Adapted x b ∧ Adapted y b := by
  obtain ⟨b,hx,hy,_⟩ := joint (segment_between x y le_rfl zero_le_one)
  exact ⟨b,hx,hy⟩

theorem patch_region [Infinite K] (φ : L →+* K) (n : ℕ) (S : Set (Tensor K C D))
    (f : Tensor K C D) (r : ℝ) : Region (patch φ n S f r) := by
  refine ⟨?_,?_⟩
  · let _ : Finite (Axis L D) :=
      Finite.of_injective (fun d : Axis L D => (⇑d))
        (fun _ _ h => DFunLike.ext _ _ (congrFun h))
    have e : patch φ n S f r = ⋃ b : Chart L C D, {x | fitted x b} ∩
        {x | Active n S (act (extend φ (changeOf b)) f) (reading x b) r} := by
      ext x
      simp [patch]
    rw [e]
    refine isClosed_iUnion_of_finite fun b => IsClosed.inter ?_ ?_
    · exact closed_all fun c => (closed_adapted (b c)).preimage
        (continuous_apply (A := fun _ : C => Flag L (D → L)) c)
    · have h : Continuous (fun x => reading x b) := continuous_pi fun c =>
        continuous_pi fun i => (continuous_ht (K := L) (b c i)).comp (continuous_apply _)
      exact (active_closed n S _ r).preimage h
  · intro x y z t hx hy ht hu hz
    choose b hb using fun c => joint (hz c)
    exact ⟨b,fun c => (hb c).2.2.1, ((patch_iff (b := b) (fun c => (hb c).1)).mp hx).mix
      ((patch_iff (b := b) (fun c => (hb c).2.1)).mp hy) ht hu (fun c => (hb c).2.2.2)⟩


end Powers

end Packed

end Holant.Channel.Filtration