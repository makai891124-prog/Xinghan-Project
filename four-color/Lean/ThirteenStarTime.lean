import ThirteenStarPlaces

/-! 对值为四的 A 邻点看后继面，对值为负二的 D 邻点看前驱面。 -/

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

theorem StarRun.right_of_a (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.site fs u) (m : CyclicFace fs u a b)
    (ad : (P.frame a).ad) (aa : (t.front a).now.la) (n : t.slope u a = 4) :
    ((t.front b).now.ld ∧ (Q.frame b).lb) ∨ ((t.front b).now.lc ∧ (Q.frame b).lc) := by
  have h := t.aligned surf len m (.inl p.1.1)
  obtain ⟨_,_,bu⟩ := edges_of_cyclic surf m
  rcases P.adjacent_row t.out p.1.1 ((cut G v).symm bu) with on|⟨outer,_⟩
  · have bc := t.front_bc on
    exact .inr ⟨ViewPair.other_cyan (ViewPair.patch_rotate (ViewPair.patch_turn h.2.1)) p.1.2 bc,
      ViewPair.rise_cyan h p.1.2 aa bc n⟩
  obtain ⟨f,_,step⟩ := t.slope_step surf len p m ad outer
  have d := f.mp aa
  have k := t.from_d p bu d
  exact .inl ⟨d,by rcases k with k|k|k <;> first | exact k.2 | omega⟩

theorem StarRun.left_of_d (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.site fs u) (m : CyclicFace fs u a b)
    (ad : (P.frame b).ad) (dd : (t.front b).now.ld) (n : t.slope u b = -2) :
    ((t.front a).now.la ∧ (Q.frame a).lc) ∨ ((t.front a).now.lc ∧ (Q.frame a).lb) := by
  have h := t.aligned surf len m (.inl p.1.1)
  obtain ⟨ua,_,_⟩ := edges_of_cyclic surf m
  rcases P.adjacent_row t.out p.1.1 ua with on|⟨outer,_⟩
  · have bc := t.front_bc on
    exact .inr ⟨ViewPair.other_cyan h.2.1 p.1.2 bc,
      ViewPair.rise_blue h p.1.2 bc dd n⟩
  obtain ⟨f,_,step⟩ := t.slope_step surf len p m outer ad
  have a := f.mpr dd
  have k := t.from_a p ((cut G v).symm ua) a
  exact .inl ⟨a,by rcases k with k|k|k <;> first | exact k.2 | omega⟩

open Xinghan.Ten (Time)
variable {w₁ w₂ w₃ w₄ : Time → Ink} {m n : ViewPair}

theorem ViewPair.aa_read (a : m.readout w₁ w₂) (b : n.readout w₃ w₄)
    (la : m.now.la) (ma : m.mid.rootA)
    (pair : (n.now.ld ∧ n.mid.lb) ∨ (n.now.lc ∧ n.mid.lc))
    (one : firstArc w₁) (two : firstArc w₃) (edge : ∀ t, w₁ t ≠ w₃ t) :
    w₁ 1 = D := by
  have g := one.forced.2.2.2.2.2.2.2.2.2.2.1 (a.1 la).1 (a.2.2.2.2.2.2.1 ma).1
  have k : w₁ 1 ≠ A ∨ w₁ 3 ≠ A := by
    rcases pair with ⟨d,lb⟩|⟨c,lc⟩
    · have v := two.forced.2.2.2.2.2.1 (b.2.1 d).1 (b.2.2.2.2.2.1 lb).1
      simp only [prefix5,List.cons.injEq] at v
      exact .inr (fun r => edge 3 (r.trans v.2.2.2.1.symm))
    have v := two.forced.2.2.2.2.2.2.2.2.2.1 (b.2.2.1 c).1 (b.2.2.2.2.1 lc).1
    simp only [prefix5,List.cons.injEq] at v
    exact .inl (fun r => edge 1 (r.trans v.2.1.symm))
  have y := g k
  simp only [prefix5,List.cons.injEq] at y
  exact y.2.1

theorem ViewPair.da_read (a : m.readout w₁ w₂) (b : n.readout w₃ w₄)
    (ld : n.now.ld) (ma : n.mid.rootA)
    (pair : (m.now.la ∧ m.mid.lc) ∨ (m.now.lc ∧ m.mid.lb))
    (one : firstArc w₂) (two : firstArc w₄) (edge : ∀ t, w₂ t ≠ w₄ t) :
    w₄ 2 = B := by
  have g := two.forced.2.2.2.2.2.2.2.2.2.2.1 (b.2.2.2.2.2.2.1 ma).2 (b.2.1 ld).2.1
  have k : w₄ 1 ≠ A ∨ w₄ 3 ≠ A := by
    rcases pair with ⟨c,lc⟩|⟨d,lb⟩
    · have v := one.forced.2.2.2.1 (a.2.2.2.2.1 lc).2 (a.1 c).2.1
      simp only [prefix5,List.cons.injEq] at v
      exact .inl (fun r => edge 1 (v.2.1.trans r.symm))
    have v := one.forced.2.2.2.2.2.2.2.2.1 (a.2.2.2.2.2.1 lb).2 (a.2.2.1 d).2.1
    simp only [prefix5,List.cons.injEq] at v
    exact .inr (fun r => edge 3 (v.2.2.2.1.trans r.symm))
  have y := g k
  simp only [prefix5,List.cons.injEq] at y
  exact y.2.2.1

end Xinghan.Joint
