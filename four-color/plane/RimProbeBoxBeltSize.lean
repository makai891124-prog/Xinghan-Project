import RimProbeBoxPaint

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {s : I → I}

variable [Fintype I]

lemma beltBase.fits (s : I → I) : willFit (beltBase s) (beltGate s) := by
  intro f u i
  have k (a) (j : Fin 7) : f (beltEdge s a j).1 ≠ f (beltEdge s a j).2 :=
    (legalPanel.mem.mp u) _ (Finset.mem_image.mpr ⟨(a,j),Finset.mem_univ _,rfl⟩)
  unfold rimCycleOK
  apply five_all
  exact ⟨k i 0,k i 1,k i 2,k i 3,(k (s i) 0).symm⟩

def beltAssembly (s : I → I) := bandGraph (beltBase s) (beltGate s)

theorem beltAssembly.size (s : I → I) :
    (beltAssembly s).card = Fintype.card I * 27 ∧
      Fintype.card (Patched (Belt I) I) = Fintype.card I * 9 + 2 := by
  rw [beltAssembly,bandGraph.card (beltGate.apart _),beltBase.card,Patched.card]
  simp only [Belt,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin]
  constructor <;> omega

theorem beltAssembly.live (s : I → I) : (legalPanel (beltAssembly s)).Nonempty :=
  (bandGraph.lifts (beltGate.apart s) (beltBase.fits s)).mpr (beltBase.painted s)

theorem beltAssembly.low (s : I → I) (m : Patched (Belt I) I → ℕ)
    (k : tipCount (beltAssembly s).toList m % 2 = 1) :
    Fintype.card I ≤ (∑ v, m v) := by
  have a := bandGraph.floor (E:=beltBase s) (m:=m) (beltGate.apart s) k
  omega
end Frontier

end Xinghan.Plane
