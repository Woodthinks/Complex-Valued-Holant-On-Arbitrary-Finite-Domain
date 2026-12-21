import Framework.Modes
import Framework.Projector

/-! The generalized-eigenvalue count for simultaneous chain queries.
Repeated products among distinct multisets are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Difference
open Holant.Interpolation Module Matrix

variable {J : Type} [Fintype J]

def products (u : J → ℂ) (r : ℕ) : List ℂ := by
  classical
  exact (Finset.univ : Finset (Sym J r)).toList.map fun s : Sym J r => ((s : Multiset J).map u).prod

theorem count_products (u : J → ℂ) (r : ℕ) :
    (products u r).length = (Fintype.card J+r-1).choose r := by
  classical
  simp [products,Sym.card_sym_eq_choose]

theorem mem_products (u : J → ℂ) (r : ℕ) (j : Fin r → J) :
    (∏ i, u (j i)) ∈ products u r := by
  classical
  unfold products
  rw [List.mem_map]
  refine ⟨Interpolate.pattern r j,Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩
  change ((((Finset.univ : Finset (Fin r)).val.map j).map u).prod) = _
  rw [Multiset.map_map]
  rfl

theorem mixed {r a : ℕ} (u : J → ℂ) (f : Fin r → J → ℕ → ℂ)
    (e : ∀ i j, (step (u j)^(a+1)) (f i j) = 0) :
    applyList (r*a+1) (products u r) (∏ i, ∑ j, f i j) = 0 := by
  rw [Fintype.prod_sum,map_sum]
  refine Finset.sum_eq_zero (fun j _ => killed (mem_products u r j) ?_)
  simpa only [Finset.card_univ,Fintype.card_fin] using
    many Finset.univ (fun i => u (j i)) (fun i => f i (j i)) (fun i => e i (j i))

variable {D : Type} [Fintype D] [DecidableEq D] (T : Matrix D D ℂ)

def chain (r b : ℕ) (n : ℕ) := power r (tab (T ^ (n+b)))

theorem chain_annihilator {a b : ℕ} (r : ℕ)
    (zero : ∀ x ∈ End.maxGenEigenspace T.toLin' 0, (T.toLin'^b) x = 0)
    (blocks : Blocks T.toLin' (a+1)) :
    applyList (r*a+1) (products (fun j : modes T.toLin' => j.val) r) (chain T r b) = 0 := by
  let M : End ℂ (D → ℂ) := T.toLin'
  let u := fun j : modes M => j.val
  have col (i : D × D) : ∃ f : modes M → ℕ → ℂ,
      (fun n : ℕ => tab (T^(n+b)) i) = ∑ j, f j ∧
      ∀ j, (step (u j)^(a+1)) (f j) = 0 := by
    obtain ⟨f,eq,hf⟩ := expansion M zero blocks (LinearMap.proj i.1) (Pi.single i.2 1)
    refine ⟨f,?_,hf⟩
    rw [← eq]
    funext n
    change tab _ i = ((T.toLin'^(n+b)) (Pi.single i.2 1)) i.1
    rw [← Matrix.toLin'_pow,Matrix.toLin'_apply,Matrix.mulVec_single_one]
    rfl
  choose f eq hf using col
  funext n w
  let L : Dual ℂ ((Fin r → D × D) → ℂ) := LinearMap.proj w
  have e : L ∘ chain T r b = ∏ i, ∑ j, f (w i) j := by
    funext t
    simp only [← eq,Finset.prod_apply]
    rfl
  change (L ∘ (applyList (r*a+1) (products u r) (chain T r b))) n = 0
  rw [map_applyList,e,mixed u (fun i => f (w i)) (fun i => hf (w i))]
  rfl

def budget (r a : ℕ) : ℕ := ((modes T.toLin').card+r-1).choose r * (r*a+1)

theorem queries {U : Matrix D D ℂ} {n a b : ℕ} (h : Chain.Stable T U n)
    (r : ℕ) (zero : ∀ x ∈ End.maxGenEigenspace T.toLin' 0, (T.toLin'^b) x = 0)
    (blocks : Blocks T.toLin' (a+1)) (j : ℕ) :
    ∃ c : Fin (budget T r a) → ℂ, ∀ L : Dual ℂ ((Fin r → D × D) → ℂ),
      L (power r (tab (U*T^j))) =
        ∑ i : Fin (budget T r a), c i * L (power r (tab (T^(i.val+b)))) := by
  let v := fun i : Fin (budget T r a) => chain T r b i.val
  let S := Submodule.span ℂ (Set.range v)
  have le : layer ((fun k => tab (T^k)) '' Set.Ici b) r ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ k from hk)
    rw [Nat.add_comm b d]
    refine window S (chain_annihilator T r zero blocks) ?_ d
    intro i hi
    rw [count_products,Fintype.card_coe] at hi
    exact Submodule.subset_span (Set.mem_range_self (f := v) ⟨i,hi⟩)
  have z : power r (tab (U*T^j)) ∈ S :=
    le (power_mem_layer (h.available b j) r)
  obtain ⟨c,ec⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp z
  refine ⟨c,fun L => ?_⟩
  rw [← ec,map_sum]
  simp only [v,chain,map_smul,smul_eq_mul]

end Holant.Framework.Difference
