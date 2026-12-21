import Framework.SmallWords
import Mathlib.Tactic.FinCases

/-! A systematic presentation of the [8,4,4] binary affine cube.
The rows of [I | J+I] and their complements are orthogonal. The
four columns in each half are indexed by the same four coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix Submodule

def row : Fin 4 → Fin 8 → K :=
  ![![1,0,0,0,0,1,1,1],![0,1,0,0,1,0,1,1],![0,0,1,0,1,1,0,1],![0,0,0,1,1,1,1,0]]

def check (i : Fin 4) : Fin 8 → K := row i + 1

def cube : Code (Fin 8) := span K (Set.range row ∪ Set.range check)

theorem row_mem (i : Fin 4) : row i ∈ cube :=
  subset_span (.inl (Set.mem_range_self _))

theorem check_mem (i : Fin 4) : check i ∈ cube :=
  subset_span (.inr (Set.mem_range_self _))

theorem dot_generators : ∀ i j,
    row i ⬝ᵥ row j=0 ∧ row i ⬝ᵥ check j=0 ∧ check i ⬝ᵥ check j=0 := by
  simp only [dotProduct,Fin.sum_univ_eight]
  decide

theorem annihilate {x : Fin 8 → K} (a : ∀ i, row i ⬝ᵥ x=0) (b : ∀ i, check i ⬝ᵥ x=0)
    {y} (m : y ∈ cube) : y ⬝ᵥ x=0 := by
  induction m using Submodule.span_induction with
  | mem y h =>
    rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact a i
    · exact b i
  | zero => rw [zero_dotProduct]
  | add _ _ _ _ h g => rw [add_dotProduct,h,g,add_zero]
  | smul _ _ _ h => rw [smul_dotProduct,h,smul_zero]

theorem cube_orth {x y} (a : x ∈ cube) (b : y ∈ cube) : x ⬝ᵥ y=0 := by
  refine annihilate (fun i => ?_) (fun i => ?_) a
  · rw [dotProduct_comm]
    exact annihilate (fun j => (dot_generators j i).1)
      (fun j => (dotProduct_comm _ _).trans (dot_generators i j).2.1) b
  · rw [dotProduct_comm]
    exact annihilate (fun j => (dot_generators j i).2.1)
      (fun j => (dot_generators j i).2.2) b

theorem cube_dual : Dual cube := by
  intro x
  refine ⟨fun a _ b => cube_orth b a,fun h => ?_⟩
  let u := ∑ i : Fin 4, x (i.castAdd 4) • row i
  have m : u ∈ cube := cube.sum_mem fun i _ => cube.smul_mem _ (row_mem i)
  let w := x-u
  have wz : w 0=0 ∧ w 1=0 ∧ w 2=0 ∧ w 3=0 := by
    simp [w,u,Fin.sum_univ_four,row]
    exact ⟨sub_self _,sub_self _,sub_self _,sub_self _⟩
  have e (i) : check i ⬝ᵥ w=0 := by
    rw [show w = x-u from rfl,dotProduct_sub,h _ (check_mem i),
      cube_orth (check_mem i) m,sub_self]
  obtain ⟨a,b,c,d⟩ := wz
  have e4 := e 0
  have e5 := e 1
  have e6 := e 2
  have e7 := e 3
  simp [dotProduct,Fin.sum_univ_eight,check,row,a,b,c,d,CharTwo.add_self_eq_zero] at e4 e5 e6 e7
  have eq : w=0 := by
    funext j
    fin_cases j <;> simp_all only [Pi.zero_apply,Fin.reduceFinMk]
  rwa [sub_eq_zero.mp eq]

theorem distinct : ∀ i j : Fin 8, i ≠ j → ∃ k, row k i ≠ row k j := by decide

theorem no_pair {i j : Fin 8} (ne : i ≠ j) : bits {i,j} ∉ cube := by
  obtain ⟨k,h⟩ := distinct _ _ ne
  exact fun m => h ((cube_dual.tied ne).mp m _ (row_mem k))

theorem cube_cut (s : Finset (Fin 8)) (p : 0<s.card) (l : s.card<8) :
    ¬ ∀ x ∈ cube, mask s x ∈ cube := by
  intro h
  have small (t : Finset (Fin 8)) (lo : 0<t.card) (hi : t.card ≤ 6)
      (c : ∀ x ∈ cube, mask t x ∈ cube) : False := by
    obtain ⟨i,m⟩ := Finset.card_pos.mp lo
    obtain ⟨j,_,ne,w⟩ := cube_dual.short t m hi c
    exact no_pair ne w
  by_cases le : s.card ≤ 6
  · exact small s p le h
  have k : sᶜ.card=8-s.card := by rw [Finset.card_compl,Fintype.card_fin]
  apply small sᶜ (by omega) (by omega)
  intro x m
  have e : mask sᶜ x = x-mask s x := by
    funext i
    by_cases a : i ∈ s <;> simp [mask,a]
  rw [e]
  exact cube.sub_mem m (h x m)

end Holant.Framework.BinaryCode
