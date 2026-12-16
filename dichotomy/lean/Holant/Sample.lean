import Holant.Resonance

/-! Sampling a cyclic orbit on an arithmetic progression preserves its
linear span when distinct eigenvalues remain distinct. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation.Orbit

open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {T : Module.End ℂ V} {a : ℂ} {n : ℕ}

theorem dual_pow (T : Module.End ℂ V) (m : ℕ) (f : Dual ℂ V) (x : V) :
    (T.dualMap ^ m) f x = f ((T ^ m) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',End.mul_apply,LinearMap.dualMap_apply,ih,pow_succ,End.mul_apply]

theorem dual_inj (ht : Function.Surjective T) : Function.Injective T.dualMap := by
  intro f g h
  ext x
  obtain ⟨y,rfl⟩ := ht x
  exact DFunLike.congr_fun h y

variable [FiniteDimensional ℂ V]

theorem dual_root (hr : Root T.dualMap a) : Root T a := by
  obtain ⟨f,hf,h⟩ := hr
  by_contra h0
  let U := T - a • LinearMap.id
  have hi : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    exact h0 ⟨x,hn,sub_eq_zero.mp hx⟩
  have hs := LinearMap.surjective_of_injective hi
  apply hf
  ext x
  obtain ⟨y,rfl⟩ := hs x
  change f (T y - a • y) = 0
  rw [map_sub,map_smul,← LinearMap.dualMap_apply,h,LinearMap.smul_apply,sub_self]

omit [FiniteDimensional ℂ V] in
theorem restrict_root {P : Submodule ℂ V} (h : ∀ x ∈ P, T x ∈ P)
    (hr : Root (T.restrict h) a) : Root T a := by
  obtain ⟨x,hx,he⟩ := hr
  exact ⟨x, fun e => hx (Subtype.ext e),congrArg Subtype.val he⟩

theorem cyclic_sample (hs : Separated T n) (ht : Function.Injective T) (hn : 0 < n)
    (u : V) (hgen : ∀ f : Dual ℂ V, (∀ k : ℕ, f ((T^k) u) = 0) → f = 0)
    (L : Dual ℂ V) (hL : ∀ k : ℕ, L (((T^n)^k) u) = 0) : L = 0 := by
  let P : Submodule ℂ (Dual ℂ V) :=
    { carrier := {f | ∀ k : ℕ, f (((T^n)^k) u) = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun {x y} hx hy k => by rw [LinearMap.add_apply,hx k,hy k,add_zero]
      smul_mem' := fun a _ hx k => by rw [LinearMap.smul_apply,hx k,smul_zero] }
  have hi : ∀ f ∈ P, (T.dualMap ^ n) f ∈ P := by
    intro f hf k
    rw [dual_pow,← End.mul_apply,← pow_succ']
    exact hf (k+1)
  by_contra h
  obtain ⟨b,f,hf,hf0,he⟩ := invariant_eigen _ P (show L ∈ P from hL) h hi
  have hd : Separated T.dualMap n :=
    fun x y hx hy => hs x y (dual_root hx) (dual_root hy)
  obtain ⟨a,ha⟩ := eigen_lift hn hd (dual_inj (LinearMap.surjective_of_injective ht)) hf0 he
  have hu : f u = 0 := by simpa using hf 0
  apply hf0
  apply hgen
  intro k
  rw [← dual_pow,pow_vec ha,LinearMap.smul_apply,hu,smul_zero]

def cyclic (T : Module.End ℂ V) (u : V) :=
  Submodule.span ℂ (Set.range (fun k : ℕ => (T^k) u))

omit [FiniteDimensional ℂ V] in
theorem cyclic_mem (T : Module.End ℂ V) (u : V) (k : ℕ) : (T^k) u ∈ cyclic T u :=
  Submodule.subset_span (Set.mem_range_self k)

omit [FiniteDimensional ℂ V] in
theorem cyclic_stable (T : Module.End ℂ V) (u : V) : ∀ x ∈ cyclic T u, T x ∈ cyclic T u := by
  suffices h : cyclic T u ≤ (cyclic T u).comap T from fun _ hx => h hx
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,← End.mul_apply,← pow_succ']
  exact cyclic_mem T u _

theorem sampled_transfer (hs : Separated T n) (ht : Function.Injective T) (hn : 0 < n)
    (u : V) (L : Dual ℂ V) (hL : ∀ k : ℕ, L (((T^n)^k) u) = 0) (m : ℕ) :
    L ((T^m) u) = 0 := by
  let W := cyclic T u
  let S : End ℂ W := T.restrict (cyclic_stable T u)
  let w : W := ⟨u,by simpa using cyclic_mem T u 0⟩
  have he (k : ℕ) : ((S^k) w).val = (T^k) u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',End.mul_apply,pow_succ' T,End.mul_apply]
      exact congrArg T ih
  have hgen : ∀ f : Dual ℂ W, (∀ k : ℕ, f ((S^k) w) = 0) → f = 0 := by
    intro f hf
    have hw : W ≤ (LinearMap.ker f).map W.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact ⟨_,LinearMap.mem_ker.mpr (hf k),he k⟩
    ext x
    obtain ⟨y,hy,e⟩ := hw x.property
    have : y = x := Subtype.ext e
    exact this ▸ LinearMap.mem_ker.mp hy
  have hS : Separated S n := fun a b ha hb => hs a b
    (restrict_root (cyclic_stable _ _) ha) (restrict_root (cyclic_stable _ _) hb)
  have hI : Function.Injective S := fun x y e => Subtype.ext (ht (congrArg Subtype.val e))
  have hz : L.comp W.subtype = 0 := by
    apply cyclic_sample hS hI hn w hgen
    intro k
    change L (((S^n)^k) w).val = 0
    rw [← pow_mul,he,pow_mul,hL]
  rw [← he]
  exact DFunLike.congr_fun hz _

end Holant.Interpolation.Orbit
