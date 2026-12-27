import ThirteenStarTwo

/-! 在原来的三块模型里使用面计数。这里的十二个面与两块推导的十二个对边位置不同。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

def StarRun.measure (fs : List (Face V)) :=
  24 + t.miss fs ≤ 2 * (P.star j fs).length ∧
  12 ≤ (P.star j fs).length ∧
  ((P.star j fs).length = 12 →
    t.hits fs = 6 ∧ t.flip.hits fs = 6 ∧
    (∀ e ∈ P.star j fs, (t.mark e = 2 ∧ t.flip.mark e = 0) ∨
      (t.mark e = 0 ∧ t.flip.mark e = 2)) ∧
    (∀ a b d, CyclicFace fs a b d → P.touches j (a,b,d) → ¬P.onBit j a →
      (P.frame a).fixedAD) ∧
    ∃ u z, u ≠ z ∧ t.site fs u ∧ t.flip.site fs z ∧
      (∀ a, Seen fs a ∧ P.onBit j a ↔ a = u ∨ a = z) ∧
      (ConnectedLinks (cut G v).edge fs → (cut G v).edge u z ∧
        ∀ a, P.onBit j a ↔ a = u ∨ a = z))

theorem StarRun.measure_surface (surf : Surface (cut G v).edge x fs) : t.measure fs := by
  refine ⟨t.loss surf,t.at_least surf,?_⟩
  intro len
  obtain ⟨q,r,k⟩ := t.six_plus_six surf len
  obtain ⟨u,z,n,a,b,y⟩ := t.two_seen surf len
  refine ⟨q,r,k,fun _ _ _ m => t.outer_fixed surf len m, u,z,n,a,b,y,?_⟩
  intro links
  have all (d : V) (on : P.onBit j d) := (y d).mp ⟨t.seen_control surf links len on,on⟩
  exact ⟨P.two_adjacent a.1.1 b.1.1 n all,fun d => ⟨all d,fun h => ((y d).mpr h).2⟩⟩

def Panel.starFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.tenFork Q R ∧
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    (((P.frame a).ad ∧ (b = d ↔ P.rSide a)) ∨
     (P.outBC j ∧ b ≠ d ∧ P.oppositeContacts Q R j b d ∧
      ∃ run : StarRun P Q R j b d, run.measure fs))

theorem Trio.star_control (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (k : P.tenFork Q R) : P.starFork Q R fs := by
  obtain ⟨_,a,j,b,d,m,on,ret,spec,l|⟨out,ne,cx⟩⟩ := h.contacts bad (surface_rim surf) k
  · exact ⟨k,a,j,b,d,m,on,ret,spec,.inl l⟩
  obtain ⟨_,_,pass,again,_⟩ := k.1
  obtain ⟨run⟩ := P.star_run Q R bad h.ab h.ac pass again out ne spec
  exact ⟨k,a,j,b,d,m,on,ret,spec,.inr ⟨out,ne,cx,run,run.measure_surface surf⟩⟩

theorem Trio.three_stars (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) :
    P.starFork Q R fs ∨ Q.starFork R P fs ∨ R.starFork P Q fs := by
  rcases h.ten_motion bad (surface_rim surf) with k|k|k
  · exact .inl (h.star_control bad surf k)
  · exact .inr (.inl (h.rot.star_control bad surf k))
  exact .inr (.inr (h.rot.rot.star_control bad surf k))

def Panel.thin (P : Panel G v x l f c) (fs : List (Face V)) :=
  ∀ j a, a ∈ l → P.onBit j a → P.returnsAt j a → P.outBC j ∧
    (P.star j fs).length ≤ 12 ∧
    ¬∃ u z, u ≠ z ∧ (cut G v).edge u z ∧
      P.degreeAD fs u = 6 ∧ P.degreeAD fs z = 6 ∧
      ∀ w, P.onBit j w ↔ w = u ∨ w = z

theorem Panel.thin_no_star (h : P.starFork Q R fs)
    (links : ConnectedLinks (cut G v).edge fs) (thin : P.thin fs) : False := by
  obtain ⟨_,a,j,b,d,m,on,ret,_,choice⟩ := h
  obtain ⟨out,small,no⟩ := thin _ _ m on ret
  rcases choice with ad|⟨_,_,_,run,_,lo,tight⟩
  · exact (P.frame_good _).mp ad.1 (out _ on).1
  obtain ⟨_,_,_,_,u,z,ne,p,q,_,l⟩ := tight (by omega)
  exact no ⟨u,z,ne,(l links).1,p.2.2.1,q.2.2.1,(l links).2⟩

theorem Trio.thin_double (h : Trio P Q R) (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (a : P.thin fs) (b : Q.thin fs)
    (d : R.thin fs) : DoubleUse G v := by
  apply byContradiction
  intro bad
  rcases h.three_stars bad surf with w|w|w
  · exact Panel.thin_no_star w links a
  · exact Panel.thin_no_star w links b
  exact Panel.thin_no_star w links d

end Xinghan.Joint
