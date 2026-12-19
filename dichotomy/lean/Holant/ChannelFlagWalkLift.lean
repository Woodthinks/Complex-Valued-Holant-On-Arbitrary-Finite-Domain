import Holant.ChannelFlagWalkFinite

/-! Signed states named by occupied points. Unnamed states have only the empty walk.
A possibly partial naming is sufficient, provided that each used name is unique. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset Gauge Pauli Pauli.FiniteForm
open scoped Classical

namespace Walk
variable {J Y : Type} {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {E : Edges ℂ X}
    (a : Y → J) (R : Edges ℂ (fun y => X (a y)))

def Lifted (i j : J) (M : Map ℂ (X i) (X j)) :=
  (i = j ∧ HEq M (Map.refl ℂ (X i))) ∨
    ∃ y z P,a y = i ∧ a z = j ∧ HEq M P ∧ R y z P

variable {a R} {i j k : J} {M : Map ℂ (X i) (X j)} {N : Map ℂ (X j) (X k)}

theorem Lifted.reverse (hr : ∀ y z P,R y z P → R z y P.inv)
    (h : Lifted a R i j M) : Lifted a R j i M.inv := by
  rcases h with ⟨rfl,hm⟩|⟨y,z,P,rfl,rfl,hmp,hp⟩
  · rw [eq_of_heq hm]
    exact .inl ⟨rfl,HEq.rfl⟩
  rw [eq_of_heq hmp]
  exact .inr ⟨z,y,P.inv,rfl,rfl,HEq.rfl,hr _ _ _ hp⟩

theorem Lifted.compose (ha : Function.Injective a)
    (hc : ∀ x y z P Q,R x y P → R y z Q → R x z (Q.comp P))
    (h : Lifted a R i j M) (g : Lifted a R j k N) : Lifted a R i k (N.comp M) := by
  rcases h with ⟨rfl,hm⟩|⟨x,y,P,rfl,rfl,hp,h⟩
  · rw [eq_of_heq hm,show N.comp (Map.refl ℂ (X i)) = N from
      Map.equivalent (Matrix.mul_one _)]
    exact g
  rw [eq_of_heq hp]
  rcases g with ⟨e,hn⟩|⟨u,z,Q,e,rfl,hq,g⟩
  · subst k
    rw [eq_of_heq hn,show (Map.refl ℂ (X (a y))).comp P = P from
      Map.equivalent (Matrix.one_mul _)]
    exact .inr ⟨x,y,P,rfl,rfl,HEq.rfl,h⟩
  obtain rfl := ha e
  rw [eq_of_heq hq]
  exact .inr ⟨x,z,Q.comp P,rfl,rfl,HEq.rfl,hc _ _ _ _ _ h g⟩

theorem lifted (ha : Function.Injective a)
    (hr : ∀ y z P,R y z P → R z y P.inv)
    (hc : ∀ x y z P Q,R x y P → R y z Q → R x z (Q.comp P))
    (he : ∀ i j M,E i j M → Lifted a R i j M)
    (h : Walk E i j M) : Lifted a R i j M := by
  induction h with
  | one => exact .inl ⟨rfl,HEq.rfl⟩
  | step i j P e => exact he i j P e
  | reverse _ h => exact h.reverse hr
  | product _ _ h g => exact h.compose ha hc g

theorem Lifted.order {n : ℕ} (ha : Function.Injective a)
    (ho : ∀ y P,R y y P → ∃ c : ℂ,P.val ^ n = c • (1 : Op (X (a y))))
    {M : Map ℂ (X i) (X i)} (h : Lifted a R i i M) :
    ∃ c : ℂ,M.val ^ n = c • (1 : Op (X i)) := by
  rcases h with ⟨_,hm⟩|⟨y,z,P,rfl,hz,hp,h⟩
  · rw [eq_of_heq hm]
    exact ⟨1,by change (1 : Op (X i)) ^ n = _;rw [one_pow,one_smul]⟩
  obtain rfl := ha hz
  rw [eq_of_heq hp]
  exact ho _ _ h

end Walk
end Holant.Channel.Filtration.Link
