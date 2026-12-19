import Holant.Residues

/-! The multiplication table for reduction in a fixed monogenic order. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Residues Polynomial

variable {D : Type} [DecidableEq D] {F : Alphabet D} (T : Model F)

def reduce (p : ℕ) : AdjoinRoot T.poly →+* T.Residue p :=
  AdjoinRoot.map (Int.castRingHom (ZMod p)) T.poly _ dvd_rfl

def basis (p : ℕ) [Fact p.Prime] : Module.Basis T.Index (ZMod p) (T.Residue p) :=
  (AdjoinRoot.powerBasisAux' (T.monic.map (Int.castRingHom (ZMod p)))).reindex
    (finCongr (reduction_degree (p := p) T))

abbrev coords (p : ℕ) [Fact p.Prime] := (basis T p).equivFun

variable {p : ℕ} [Fact p.Prime]

theorem read_coord (x : T.Residue p) (i : T.Index) :
    coords T p x i = (AdjoinRoot.modByMonicHom (T.monic.map (Int.castRingHom (ZMod p))) x).coeff i.val := by
  rw [coords,Module.Basis.equivFun_apply,basis,Module.Basis.repr_reindex_apply,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rfl

theorem fixed_coord (x : AdjoinRoot T.poly) (i : T.Index) :
    coords T p (reduce T p x) i = (T.basis.repr x i : ZMod p) := by
  rw [read_coord,Model.basis,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  let φ := Int.castRingHom (ZMod p)
  have h : (AdjoinRoot.modByMonicHom T.monic x).map φ =
      AdjoinRoot.modByMonicHom (T.monic.map φ) (reduce T p x) := by
    induction x using AdjoinRoot.induction_on with
    | ih t =>
      rw [AdjoinRoot.modByMonicHom_mk, Polynomial.map_modByMonic φ T.monic]
      rw [reduce,AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
        ← AdjoinRoot.algebraMap_eq,← Polynomial.aeval_def, AdjoinRoot.aeval_eq,
        AdjoinRoot.modByMonicHom_mk]
  rw [← h, Polynomial.coeff_map]
  rfl

theorem fixed_basis (i : T.Index) : reduce T p (T.basis i) = basis T p i := by
  apply (coords T p).injective
  funext j
  rw [fixed_coord,coords,Module.Basis.equivFun_apply,Module.Basis.repr_self_apply,
    Module.Basis.repr_self_apply]
  split <;> simp

theorem multiply (x y : T.Residue p) (k : T.Index) :
    coords T p (x * y) k = ∑ i : T.Index, ∑ j : T.Index,
      coords T p x i * (coords T p y j * (T.basis.repr (T.basis i * T.basis j) k : ZMod p)) := by
  have h (i j : T.Index) : coords T p (basis T p i * basis T p j) k =
      (T.basis.repr (T.basis i * T.basis j) k : ZMod p) := by
    rw [← fixed_basis,← fixed_basis,← map_mul,fixed_coord]
  conv_lhs => rw [← (basis T p).sum_repr x,← (basis T p).sum_repr y]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Holant.Oracle.Modular
