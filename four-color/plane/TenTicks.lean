import ClockFace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


/-- A binary observer is only constrained on the short steps. -/
structure SplitShort (G : Hypermap D) (u : D → Fifth) (s : D → Bool) : Prop where
  face : ∀ x, s (G.face x) = s x
  opposite : ∀ x, ¬Long5 (u x) → s (G.edge x) ≠ s x

def tick (a : Fifth) (b : Bool) : ℤ :=
  a.val + if decide (a.val % 2 = 1) = b then 0 else 5

def residue (t : ℤ) : Fifth := ⟨(t%5).toNat, by omega⟩
def parityBit (t : ℤ) : Bool := decide (t % 2 = 1)

lemma tick_residue (a : Fifth) (b : Bool) : residue (tick a b) = a := by
  apply Fin.ext
  unfold residue tick
  split <;> simp only <;> omega

lemma tick_bit (a : Fifth) (b : Bool) : parityBit (tick a b) = b := by
  unfold tick parityBit
  cases b <;> simp <;> split <;> omega

lemma tick_full (t : ℤ) : 10 ∣ t - tick (residue t) (parityBit t) := by
  apply Int.dvd_of_emod_eq_zero
  unfold tick residue parityBit
  simp only [decide_eq_decide]
  split <;> omega

lemma far5 : ∀ a b : Fifth, Long5 (b-a) ↔
    ((b.val:ℤ) - a.val) % 5 = 2 ∨ ((b.val:ℤ) - a.val) % 5 = 3 := by
  unfold Long5
  decide

/-- Exactly the six allowed residues ±1, ±2, ±3 modulo ten. -/
lemma tick_near {x y : ℤ} :
    (∃ d, smallArc d ∧ 10 ∣ y-x-d) ↔
      residue y ≠ residue x ∧
        (¬Long5 (residue y - residue x) → parityBit y ≠ parityBit x) := by
  rw [far5,ne_eq,Fin.ext_iff]
  simp only [smallArc,residue,parityBit,ne_eq,decide_eq_decide]
  constructor
  · rintro ⟨d,⟨l,h,n⟩,e⟩
    have q := Int.emod_eq_zero_of_dvd e
    omega
  · intro h
    let d := (y-x)%10
    by_cases e : d ≤ 3
    · refine ⟨d,?_,Int.dvd_of_emod_eq_zero ?_⟩ <;> unfold d at * <;> omega
    · refine ⟨d-10,?_,Int.dvd_of_emod_eq_zero ?_⟩ <;> unfold d at * <;> omega

theorem ten_join {k : D → Fifth} (hk : Five G k) (hb : SplitShort G (diff5 G k) s) :
    ClockFace G 10 (fun x => tick (k x) (s x)) := by
  constructor
  · intro x
    rw [hk.same,hb.face]
  · intro x
    rw [tick_near,tick_residue,tick_residue,tick_bit,tick_bit]
    exact ⟨hk.apart x,hb.opposite x⟩

theorem ten_split {k : D → ℤ} (hk : ClockFace G 10 k) :
    Five G (residue ∘ k) ∧ SplitShort G (diff5 G (residue ∘ k)) (parityBit ∘ k) := by
  refine ⟨⟨?_,fun x => congrArg residue (hk.same x)⟩,
    ⟨fun x => congrArg parityBit (hk.same x),?_⟩⟩
  · exact fun x => (tick_near.mp (hk.near x)).1
  · exact fun x => (tick_near.mp (hk.near x)).2

theorem split_short_iff [Fintype D] (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ k s, Five G k ∧ SplitShort G (diff5 G k) s := by
  rw [clock_iff hp h (by decide : (10:ℤ) ≤ 10)]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,_,ten_split hk⟩
  · rintro ⟨k,s,hk,hs⟩
    exact ⟨_,ten_join hk hs⟩

end Xinghan.Plane
