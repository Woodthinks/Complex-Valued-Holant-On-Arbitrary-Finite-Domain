import Holant.MachineFibreJointKeyDigits

/-! Turn one sector reading into a packet key before specializing to a terminal branch. -/
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Oracle.Book Oracle.Chart Matrix Physical Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Algebra (S x).K (K x)] {e : Oracle.Index K} {a b d w : ℕ}
  {P : ∀ q : HeadRequest S,Fin b → Matrix D D (K q.1)}
  {Q : ∀ q : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K q.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b) (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)
  (layout : ∀ x,BondLayout (S x) a)
  (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
  (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
  (packets : HeadPacketReads enc e (fun x => (layout x).layout) w)

variable (x : X) (v : Fin (vertexCount (d:=S x)))

local notation "site" => ((S x).nodes.order.symm v)
local notation "fibreValue" => (packets.jointCoefficients A choice live layout degree purePositive x v)
local notation "wire" => (fun u i => edge (S x).pin u i)

theorem joint_key_for_value (u : (S x).W) (owner : u = (site))
    (value : K x) (read : FormalEnd (S x) a → ℕ)
    (sector : ∃ z : ∀ i : (S x).I u,sectorCoordinate A.sectors x (wire u i) (choice x (wire u i)),
      (S x).terminalSectorTable (algebraMap (S x).K (K x))
        (fun e => A.sectors.U ⟨x,e⟩) (fun e => A.sectors.V ⟨x,e⟩) (choice x) u z = value ∧
      ∀ e i,(S x).formalIncidence e = ⟨u,i⟩ →
        (((A.books (choice x (wire u i))).letters ⟨⟨x,wire u i⟩,live x (wire u i)⟩ (z i))
          ((S x).formalSlot e)).val = read e) :
    ∃ k : (packets.fibre x).Key v, fibreValue k = value ∧ packets.KeyDigits x v k read := by
  obtain ⟨z,h,hd⟩ := sector
  obtain ⟨k,valueAt,digits⟩ :=
    packets.joint_key_of_digits A choice live layout degree purePositive x v u owner z read hd
  exact ⟨k,valueAt.trans h,digits⟩

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
