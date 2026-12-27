import ThirteenStarRing

/-! 入口是从 AD 邻点指向指定顶点的有向边出现。所有角的势差按边表抵消。 -/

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

def Panel.into (P : Panel G v x l f c) (u : V) (e : Edge V) :=
  e.2 = u ∧ (P.frame e.1).ad

noncomputable def Panel.entries (P : Panel G v x l f c) (fs : List (Face V)) (u : V) :=
  (fs.flatMap sides).filter (fun e => decide (P.into u e))

noncomputable def Panel.degreeAD (P : Panel G v x l f c) (fs : List (Face V)) (u : V) :=
  (P.entries fs u).length

noncomputable def StarRun.change (u : V) (e : Edge V) :=
  (if e.2 = u then t.angle u e.1 else 0) - (if e.1 = u then t.angle u e.2 else 0)

theorem StarRun.change_zero (surf : Surface (cut G v).edge x fs) (p : t.blue u) :
    ((fs.flatMap sides).map (t.change u)).sum = 0 := by
  have off (a : Seat) : x a ≠ u := by
    intro e
    have tag := p.1
    rw [← e] at tag
    unfold Panel.onBit at tag
    rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨a,rfl⟩)] at tag
    cases tag
  have rev (a b : V) : t.change u (a,b) = - t.change u (b,a) := by
    simp only [change]
    omega
  have bd : ((border x).map (t.change u)).sum = 0 := by simp [border,change,off]
  obtain ⟨_,ins,ord⟩ := surf
  rw [Ten.perm_sum (ord.map _),List.map_append,List.sum_append,List.map_append,
    List.sum_append,Ten.sum_opposite _ rev,bd]
  omega

theorem StarRun.around_corner (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs a b d) :
    (t.scale fs u * (t.change u (a,b) + t.change u (b,d) + t.change u (d,a) -
      2 * (unitOf (P.into u (a,b)) + unitOf (P.into u (b,d)) + unitOf (P.into u (d,a))))) % 12 = 0 := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  have nz {y z} (e : (cut G v).edge y z) : y ≠ z := fun h =>
    (cut G v).irr _ (h ▸ e)
  by_cases ha : a = u
  · subst a
    simpa [change,Panel.into,nz ((cut G v).symm ab),nz da,unitOf,Int.sub_eq_add_neg,Int.add_comm]
      using t.ring_step surf len p m
  by_cases hb : b = u
  · subst b
    simpa [change,Panel.into,ha,nz ((cut G v).symm bd),unitOf,Int.sub_eq_add_neg]
      using t.ring_step surf len p (cyclic_next m)
  by_cases hd : d = u
  · subst d
    simpa [change,Panel.into,ha,hb,unitOf,Int.sub_eq_add_neg]
      using t.ring_step surf len p (cyclic_next (cyclic_next m))
  simp [change,Panel.into,ha,hb,hd,unitOf]

theorem StarRun.ring_balance (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) :
    (t.scale fs u * (2 * (P.degreeAD fs u : Int))) % 12 = 0 := by
  let k := t.scale fs u
  let y := fun e : Edge V => unitOf (P.into u e)
  have sum (L : List (Face V)) (sub : L ⊆ fs) :
      (k * (((L.flatMap sides).map (t.change u)).sum -
        2 * ((L.flatMap sides).map y).sum)) % 12 = 0 := by
    induction L with
    | nil => simp
    | cons e L ih =>
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      obtain ⟨a,b,d⟩ := e
      have h := t.around_corner surf len p (a:=a) (b:=b) (d:=d) (.inl (sub List.mem_cons_self))
      simp only [List.flatMap_cons,List.map_append,List.sum_append]
      have re (a b c d : Int) : k * (a+b-2*(c+d)) = k * (a-2*c) + k * (b-2*d) := by
        rw [← Int.mul_add]
        congr 1
        omega
      rw [re]
      simp only [sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.add_zero,← Int.add_assoc,k,y] at tail ⊢
      omega
  have cnt (es : List (Edge V)) : (es.map y).sum =
      ((es.filter (fun e => decide (P.into u e))).length : Int) := by
    induction es with
    | nil => simp
    | cons e l ih => by_cases h : P.into u e <;> simp [ih,y,h,unitOf] at * <;> omega
  have r := sum _ (fun _ h => h)
  rw [t.change_zero surf p,cnt,Int.zero_sub,Int.mul_neg] at r
  unfold k at r
  unfold Panel.degreeAD Panel.entries
  omega

end Xinghan.Joint
