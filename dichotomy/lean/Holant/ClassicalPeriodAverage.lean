import Holant.ClassicalPeriodPower
import Holant.ClassicalPeriodChoice
import Holant.ClassicalPeriodWalk

/-!
# Averaging all returns on a block

Repeated powers kill all off-diagonal maps. The remaining histories
contribute the same transfer with strictly positive multiplicities.
The resulting single physical gate is invertible on every support.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D J : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : J → Op X} {r s : J → J → Map X X → Prop}


namespace Rows

variable [Fintype J] [DecidableEq J]
  (L : Rows S U P r) {M : J → Map X X}

def mass (x : J) := ∑ i, if L.a i = x ∧ L.b i = x ∧ L.maps i ≠ 0 then
  (L.E i).trace else 0

omit [DecidableEq X] [DecidableEq D] [Nonempty D] [Fintype J] in
theorem mass_pos (x : J) {T : Map X X} (h : r x x T) : 0 < L.mass x := by
  obtain ⟨i,hx,hy,ht⟩ := L.onto h
  obtain ⟨_,_,he⟩ := L.transfer h
  apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,?_⟩
  · intro j _
    split
    · exact (L.code.sectors.strict j).le
    exact le_rfl
  rw [ite_eq_left (And.intro hx (And.intro hy (ht.trans_ne (map_live he))))]
  exact L.code.sectors.strict i

theorem average (H : Physical S) (h : Sectors P) (hw : ∀ x, r x x (M x))
    {n m : ℕ} (hn : 0 < n) (hx : Fintype.card X ^ 4 ≤ n)
    (hm : 2 ≤ m) (hd : n.factorial ∣ m) :
    U.Allows S (∑ x, L.mass x • (partialTrace (M x ^ m))ᵀ) := by
  have hu := powered_return H L.code L.physical (show 0 < m by omega)
  refine Eq.mp (congrArg (U.Allows S) ?_) hu
  simp only [mass,Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz' : partialTrace (0 : Map X X) = 0 := by ext; simp [partialTrace]
  rw [Finset.sum_eq_single_of_mem (L.a i) (Finset.mem_univ _)]
  · by_cases hz : L.maps i = 0
    · simp [hz,zero_pow (show m ≠ 0 by omega),hz']
    obtain ⟨_,_,ha⟩ := L.transfer (L.source i hz)
    by_cases he : L.b i = L.a i
    · rw [ite_eq_left (And.intro rfl (And.intro he hz))]
      have hg := L.source i hz
      rw [he] at hg ha
      obtain ⟨_,_,hb⟩ := L.transfer (hw (L.a i))
      have hh := L.comparable hg (hw (L.a i))
      rw [hh.same_power H (h.adj _) ha hb hn hx hd]
    rw [vanishes ha (h.orth _ _ he) hm]
    simp [he,hz']
  intro x _ hx'
  rw [ite_eq_right (fun he => hx' he.1.symm),zero_smul]

include L in
theorem gate (H : Physical S) (h : Sectors P) (hw : ∀ x, r x x (M x))
    (c : ∀ x, Choice (P x) (M x))
    {n m : ℕ} (hn : 0 < n) (hx : Fintype.card X ^ 4 ≤ n)
    (hm : 2 ≤ m) (hd : n.factorial ∣ m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card X ^ Fintype.card J ∧
      ∃ z : J → ℂ, (∀ x, z x ≠ 0) ∧
      U.Allows S (∑ x, z x • ((c x).inverse ^ (m*k))) := by
  obtain ⟨k,hk,hb,ht⟩ := Choice.common c (show 0 < m by omega)
  choose z hz he using ht
  refine ⟨k,hk,hb,fun x => L.mass x * z x,
    fun x => mul_ne_zero (L.mass_pos x (hw x)).ne' (hz x),?_⟩
  have hmk : 2 ≤ m*k := hm.trans (Nat.le_mul_of_pos_right m hk)
  have ha := L.average H h hw hn hx hmk (dvd_mul_of_dvd_left hd k)
  simp only [he,smul_smul] at ha
  exact ha

end Rows

end Route

end Holant.Pauli

