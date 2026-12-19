import Holant.ClassicalCompare

/-!
# Projective lines from physical controls

The positive test is made on the original matrix wires. The proof
reads the label comparison through a sector basis, including repeated
eigenvalues and arbitrary positive multiplicities, and derives the
abelian group law on the recovered lines.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reader

open Mixing

variable {X Y A I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Zero I]
  {E : I → Op X} {ι : Type} {β : ι → Type} {a : Tag β X} {Γ : TypedReturns β}
  (R : Reader E A) (h : Register.Resolution E)
  (Q : Splitting Y I) (f : I → I → I → ℂ)
  (hp : ∀ i j k, 0 ≤ f i j k)
  (hit : ∀ i j k, f i j k ≠ 0 ↔ Q.Hits i j k)
  (gate : cube E f ∈ Γ.gates ((a.pair a).pair a))
  (t3 : PassesOn Γ (a.pair a) a)
  (t2 : PassesOn Γ a a)

include R hp hit gate t3 in
theorem tested_product : Q.Positive := by
  obtain ⟨M,hM,hm⟩ := (R.pair R).support R (fun p => f p.1 p.2)
    (fun _ _ => hp _ _ _) (t3 _ gate)
  exact ⟨M,hM,fun s t u => (hm (s,t) u).trans (hit s t u)⟩

include R h hp hit gate t2 in
theorem tested_commuting [Nonempty Y] (pos : Q.Positive) :
    (Q.lines pos).CommutationTest := by
  obtain ⟨M,hM,hm⟩ := R.support R (comparison E f) (comparison_nonnegative h hp)
    (t2 _ (comparison_mem h f gate))
  let T := Q.lines pos
  have he (s u t : I) : f s u t ≠ 0 ↔ u = T.op s t :=
    (hit s u t).trans (T.hit_iff_product s t u)
  refine ⟨M,hM,?_⟩
  intro s t
  rw [hm]
  change comparison E f s t ≠ 0 ↔ T.op s t = T.op t s
  rw [comparison,Finset.sum_eq_single (T.op s t)]
  · rw [mul_ne_zero_iff,mul_ne_zero_iff,he,he,eq_self,true_and,and_iff_right (h.trace_ne _)]
  · intro u _ hu
    have hz := not_not.mp (mt (he s u t).mp hu)
    rw [hz,zero_mul,mul_zero]
  exact fun he => (he (Finset.mem_univ _)).elim

variable [Nonempty Y]

def recovered :
    let pos := R.tested_product Q f hp hit gate t3
    let T := Q.lines pos
    let _ := T.group (R.tested_commuting h Q f hp hit gate t2 pos)
    Projective Y I := by
  let pos := R.tested_product Q f hp hit gate t3
  exact (Q.lines pos).projective (R.tested_commuting h Q f hp hit gate t2 pos)

end Reader

namespace Splitting

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [Zero I] (Q : Splitting X I)

def weight (s t u : I) : ℂ := Q.incidence (s,t) u

theorem weight_hits (s t u : I) : Q.weight s t u ≠ 0 ↔ Q.Hits s t u :=
  Complex.ofReal_ne_zero.trans (Q.incident s t u)

theorem weight_nonnegative (s t u : I) : 0 ≤ Q.weight s t u :=
  Complex.nonneg_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _),rfl⟩

end Splitting

end Holant.Pauli

