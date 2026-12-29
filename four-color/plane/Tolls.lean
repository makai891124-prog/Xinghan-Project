import Minty

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


def progress5 (a b : Fifth) : ℤ :=
  (b.val : ℤ) - (a.val : ℤ) + if a.val < b.val then 0 else 5

def tariff (a b : Fifth) : ℤ := 5 - 4 * progress5 a b

def tolls (G : Hypermap D) (c : D → Fifth) :=
  Street G (fun _ => True) (fun x => tariff (c x) (c (G.edge x)))

lemma tariff_shift (a b : Fifth) :
    tariff a b = 5 * tilt a b - 4 * ((b.val : ℤ) - (a.val : ℤ)) := by
  unfold tariff progress5 tilt
  split <;> omega

variable {c : D → Fifth}

/-- A change of origin plus dilation. The inverse uses a floor, so even
    a potential with no prescribed residues can be used. -/
theorem rescale_minty [Finite D] (h : G.Plain) (hc : Five G c) :
    Nonpositive (minty G c) ↔ Nonpositive (tolls G c) := by
  rw [minty,tolls,street_paths h (fun _ _ => trivial),street_paths h (fun _ _ => trivial)]
  constructor
  · rintro ⟨p,hf,hi⟩
    refine ⟨fun x => 5*p x - 4*(c x).val,?_,?_⟩
    · intro x
      simp only [hf,hc.same]
    · intro x _
      have e := hi x trivial
      dsimp only
      rw [tariff_shift]
      omega
  · rintro ⟨p,hf,hi⟩
    refine ⟨fun x => (p x + 4*(c x).val)/5,?_,?_⟩
    · intro x
      simp only [hf,hc.same]
    · intro x _
      have e := hi x trivial
      rw [tariff_shift] at e
      dsimp only
      omega

lemma arc_progress {a b : ℤ} (h : smallArc (b-a)) :
    a + tariff (residue a) (residue b) ≤ b := by
  simp only [tariff,progress5,residue]
  unfold smallArc at h
  by_cases e : (a%5).toNat < (b%5).toNat <;>
    simp only [e,ite_false,ite_true] <;> omega

/-- No change whatsoever to the given five-colouring or its order. -/
theorem short_to_minty [Fintype D] {s : D → Bool} (hp : G.Planar) (h : G.PlainCubic)
    (hc : Five G c) (hs : SplitShort G (diff5 G c) s) :
    Nonpositive (minty G c) := by
  obtain ⟨a,ha,hb,he,_⟩ := exact_short hp h hc hs
  apply (rescale_minty h.plain hc).mpr
  apply bounded_journeys (p:=a)
  refine street_bound.mpr ⟨ha.1,fun x _ => ?_⟩
  simpa only [he] using arc_progress (hb x)

end Xinghan.Plane
