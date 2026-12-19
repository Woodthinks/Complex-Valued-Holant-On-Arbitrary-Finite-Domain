import Holant.SixRules

/-! The mixed span of all returns is itself a system of returns.
Closure under adjoints uses conjugate linearity. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

namespace Rules
variable (R : Rules C D)

def mix : Rules C D where
  atPort P := {M | Has (R.atPort P) M}
  one := has R.one
  mul := by
    intro X _ P M N h k
    exact Has.linear h (LinearMap.mulRight ℂ N) fun M hM =>
      Has.linear k (LinearMap.mulLeft ℂ M) fun _ hN => has (R.mul hM hN)
  adj := by
    intro X P M h
    exact Has.anti h Matrix.conjTranspose Matrix.conjTranspose_add Matrix.conjTranspose_smul
      fun _ hM => has (R.adj hM)
  pair := by
    intro X Y P Q M N h k
    let a (N : Op Y) : Op X →ₗ[ℂ] Op (X × Y) :=
      { toFun M := M ⊗ₖ N
        map_add' := by intros; rw [Matrix.add_kronecker]
        map_smul' := by intros; rw [Matrix.smul_kronecker]; rfl }
    let b (M : Op X) : Op Y →ₗ[ℂ] Op (X × Y) :=
      { toFun N := M ⊗ₖ N
        map_add' := by intros; rw [Matrix.kronecker_add]
        map_smul' := by intros; rw [Matrix.kronecker_smul]; rfl }
    exact Has.linear h (a N) fun M hM =>
      Has.linear k (b M) fun _ hN => has (R.pair hM hN)
  trace := by
    intro X Y _ P Q M h
    let a : Op (X × Y) →ₗ[ℂ] Op X :=
      { toFun := left
        map_add' := by intros; ext; simp [left,Finset.sum_add_distrib]
        map_smul' := by intros; ext; simp [left,Finset.mul_sum] }
    exact Has.linear h a fun _ hM => has (R.trace hM)
  move := by
    intro X Y P Q e M he h
    let a : Op Y →ₗ[ℂ] Op X :=
      { toFun N := N.submatrix e e
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact Has.linear h a fun _ hM => has (R.move he hM)
  reverse := by
    intro X Y P Q M h
    let a : Op (X × Y) →ₗ[ℂ] Op (X × Y) :=
      { toFun := reverseLast
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact Has.linear h a fun _ hM => has (R.reverse hM)
  turn := by
    intro X P M h
    let a : Op (X × X) →ₗ[ℂ] Op (X × X) :=
      { toFun := shuffle
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact Has.linear h a fun _ hM => has (R.turn hM)

theorem mix_powers : R.mix.powers := by
  intro X _ _ P M hp hm t
  apply positive_power hp t
  intro n hn
  clear hn
  change M ^ n ∈ R.mix.atPort P
  induction n with
  | zero => rw [pow_zero]; exact R.mix.one
  | succ n ih => rw [pow_succ]; exact R.mix.mul (ih) hm

theorem mix_scales : R.mix.scales := fun h c => Has.scale h c

theorem mix_tests (h : R.tests) : R.mix.tests := by
  intro X Y _ _ P Q M hm
  let L : Op (X × Y) →ₗ[ℂ] Marginal.Tensor (X × Y) X Y :=
    { toFun N k x y := N (x,y) k
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh : Has (L '' R.atPort (P.pair Q)) (L M) :=
    Has.linear hm L fun N hN => has ⟨N,hN,rfl⟩
  apply hh.pass
  rintro _ ⟨N,hN,rfl⟩
  exact h hN

end Rules
end Holant.Six
