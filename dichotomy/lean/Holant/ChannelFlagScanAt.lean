import Holant.ChannelFlagScanPair
import Holant.DescentPlace

/-!
# Integral operators respecting their residue filtrations
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

def Good (v : Place K) (z : ℂ) : Prop := v.A.valuation z = 1

def At (v : Place K) (G : View K X) (A : Op ℂ X) : Prop :=
  ∃ M : Op v.A X, v.A.subtype.mapMatrix M = A ∧ Stable G (v.reduce.mapMatrix M)

theorem Good.inv {z : ℂ} (h : Good v z) : Good v z⁻¹ := by
  unfold Good at *
  rw [map_inv₀,h,inv_one]

theorem Good.mul {z u : ℂ} (h : Good v z) (e : Good v u) : Good v (z*u) := by
  unfold Good at *
  rw [map_mul,h,e,one_mul]

theorem Good.ne {z : ℂ} (h : Good v z) : z ≠ 0 := by
  rintro rfl
  simp [Good] at h

theorem At.zero (v : Place K) (G : View K X) : At v G 0 :=
  ⟨0,map_zero _,by rw [map_zero]; exact (layer G 0).zero_mem⟩

theorem At.one (v : Place K) (G : View K X) : At v G 1 :=
  ⟨1,map_one _,by rw [map_one]; exact unit G⟩

theorem At.add (ha : At v G A) (hb : At v G B) : At v G (A+B) := by
  obtain ⟨M,rfl,hm⟩ := ha
  obtain ⟨N,rfl,hn⟩ := hb
  exact ⟨M+N,map_add _ _ _,by rw [map_add]; exact (layer G 0).add_mem hm hn⟩

theorem At.sub (ha : At v G A) (hb : At v G B) : At v G (A-B) := by
  obtain ⟨M,rfl,hm⟩ := ha
  obtain ⟨N,rfl,hn⟩ := hb
  exact ⟨M-N,map_sub _ _ _,by rw [map_sub]; exact (layer G 0).sub_mem hm hn⟩

theorem At.mul (ha : At v G A) (hb : At v G B) : At v G (A*B) := by
  obtain ⟨M,rfl,hm⟩ := ha
  obtain ⟨N,rfl,hn⟩ := hb
  exact ⟨M*N,map_mul _ _ _,by rw [map_mul]; exact hm.mul hn⟩

theorem At.scale (ha : At v G A) {z : ℂ} (hz : z ∈ v.A) : At v G (z • A) := by
  obtain ⟨M,rfl,hm⟩ := ha
  let u : v.A := ⟨z,hz⟩
  refine ⟨u • M,by ext; simp [u],?_⟩
  have he : v.reduce.mapMatrix (u • M) = v.reduce u • v.reduce.mapMatrix M := by
    ext; simp
  rw [he]
  exact (layer G 0).smul_mem _ hm

theorem At.smul (ha : At v G A) {z : ℂ} (hz : Good v z) : At v G (z • A) :=
  ha.scale ((v.A.valuation_le_one_iff _).mp hz.le)

theorem At.sum {L : Type} {s : Finset L} {a : L → Op ℂ X}
    (h : ∀ i ∈ s, At v G (a i)) : At v G (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact At.zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem At.pair (ha : At v G A) (hc : At v H C) : At v (G.pair H) (A ⊗ₖ C) := by
  obtain ⟨M,rfl,hm⟩ := ha
  obtain ⟨N,rfl,hn⟩ := hc
  have he {R : Type} [CommRing R] (φ : v.A →+* R) :
      φ.mapMatrix (M ⊗ₖ N) = φ.mapMatrix M ⊗ₖ φ.mapMatrix N := by
    ext ⟨i,j⟩ ⟨k,l⟩; simp
  exact ⟨M ⊗ₖ N,he _,by rw [he]; exact hm.pair hn⟩

theorem At.dual (ha : At v G A) : At v G.dual Aᵀ := by
  obtain ⟨M,rfl,hm⟩ := ha
  exact ⟨Mᵀ,rfl,hm.dual⟩

theorem At.trace {A : Op ℂ (X × Y)} (ha : At v (G.pair H) A) : At v G (trR A) := by
  obtain ⟨M,rfl,hm⟩ := ha
  have he {R : Type} [CommRing R] (φ : v.A →+* R) :
      φ.mapMatrix (trR M) = trR (φ.mapMatrix M) := by
    ext i j; simp [trR]
  exact ⟨trR M,he _,by rw [he]; exact hm.trace_right⟩

theorem At.clasp {A : Op ℂ (X × Y)} {B : Op ℂ (Z × Y)}
    (ha : At v (G.pair H) A) (hb : At v (I.pair H) B) :
    At v (G.pair I) (clasp A B) := by
  obtain ⟨M,rfl,hm⟩ := ha
  obtain ⟨N,rfl,hn⟩ := hb
  have he {R : Type} [CommRing R] (φ : v.A →+* R) :
      φ.mapMatrix (ReplayOp.clasp M N) = ReplayOp.clasp (φ.mapMatrix M) (φ.mapMatrix N) := by
    ext i j; simp [ReplayOp.clasp]
  exact ⟨ReplayOp.clasp M N,he _,by rw [he]; exact hm.clasp_right hn⟩


end ReplayOp
end Holant.Channel.Filtration