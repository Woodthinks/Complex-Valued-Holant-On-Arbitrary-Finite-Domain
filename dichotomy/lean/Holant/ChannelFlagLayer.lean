import Holant.ChannelFlagExtension
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Truncated tensor words

A single finite-dimensional representation contains every polynomial
functional up to a prescribed degree, with no division by factorials.
Terms retain the order of their letters in all characteristics.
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


abbrev Terms (X : Type) (n : ℕ) := Σ l : Fin (n+1), Fin l.val → X

variable {X : Type} {n : ℕ}

def tensor (n : ℕ) (u : X → K) (a : Terms X n) := ∏ i, u (a.2 i)

def append (x : X) (a : Terms X n) : Terms X (n+1) :=
  ⟨a.1.succ,Fin.cons x a.2⟩

def slice (x : X) (n : ℕ) :
    (Terms X (n+1) → K) →ₗ[K] (Terms X n → K) where
  toFun f a := f (append x a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_tensor (x : X) (n : ℕ) (u : X → K) :
    slice x n (tensor (n+1) u) = u x • tensor n u := by
  funext a
  change (∏ i : Fin (a.1.val+1), u (Fin.cons (α := fun _ => X) x a.2 i)) = u x * ∏ i, u (a.2 i)
  simp [Fin.prod_univ_succ]

theorem functionals (p : MvPolynomial X K) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∃ L : (Terms X n → K) →ₗ[K] K, ∀ u : X → K,
      L (tensor n u) = MvPolynomial.eval u p := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    refine ⟨0,fun n _ => ?_⟩
    let a : Terms X n := ⟨0,fun i : Fin 0 => i.elim0⟩
    refine ⟨b • LinearMap.proj a,fun u => ?_⟩
    change b * (∏ i : Fin 0, u (a.2 i)) = _
    simp
  | add p q hp hq =>
    obtain ⟨l,h₁⟩ := hp
    obtain ⟨m,h₂⟩ := hq
    refine ⟨max l m,fun n h => ?_⟩
    obtain ⟨L,hL⟩ := h₁ n ((le_max_left _ _).trans h)
    obtain ⟨M,hM⟩ := h₂ n ((le_max_right _ _).trans h)
    exact ⟨L+M,fun u => by rw [LinearMap.add_apply,hL,hM,map_add]⟩
  | mul_X p x hp =>
    obtain ⟨l,h⟩ := hp
    refine ⟨l+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨L,hL⟩ := h n (Nat.le_of_succ_le_succ hn)
      refine ⟨L.comp (slice x n),fun u => ?_⟩
      rw [LinearMap.comp_apply,slice_tensor,map_smul,hL,map_mul,MvPolynomial.eval_X,smul_eq_mul,mul_comm]

abbrev Term (C D : Type) (n : ℕ) := Terms (Word C D) n
abbrev Layer (K C D : Type) (n : ℕ) := Term C D n → K

def move (n : ℕ) (g : Group K C D) : Layer K C D n →ₗ[K] Layer K C D n where
  toFun f a := ∑ y : Fin a.1.val → Word C D, (∏ i, kernel g (a.2 i) (y i)) * f ⟨a.1,y⟩
  map_add' f h := by
    funext a
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' b f := by
    funext a
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem move_tensor (n : ℕ) (g : Group K C D) (f : Tensor K C D) :
    move n g (tensor n f) = tensor n (act g f) := by
  funext a
  simp only [move,LinearMap.coe_mk,AddHom.coe_mk,tensor,act,Fintype.prod_sum,prod_mul_distrib]

def family (n : ℕ) (S : Set (Tensor K C D)) := {u | ∃ f ∈ S, ∃ g, tensor n (act g f) = u}

def space (n : ℕ) (S : Set (Tensor K C D)) := Submodule.span K (family n S)

variable {S : Set (Tensor K C D)}

theorem mem {f : Tensor K C D} (hf : f ∈ S) (n : ℕ) : tensor n f ∈ space n S :=
  Submodule.subset_span ⟨f,hf,1,by rw [act_one]⟩

theorem invariant (g : Group K C D) {u : Layer K C D n} (h : u ∈ space n S) :
    move n g u ∈ space n S := by
  apply (show space n S ≤ (space n S).comap (move n g) from ?_) h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f,hf,q,rfl⟩
  exact Submodule.subset_span ⟨f,hf,g*q,by rw [act_mul,move_tensor]⟩


end Powers

end Packed

end Holant.Channel.Filtration