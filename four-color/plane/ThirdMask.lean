import ArcFactorial

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
/-- The colour at the fault and the extra shade give one part.
    The two colours used for the desired path give the other part. -/
def shaded (f : V → Hue) (j : V) := f j = black ∨ f j = blue

def thirdRow (x i b : V) (Z M : V → Prop) (f : V → Hue) :=
  f x = black ∧ f i = black ∧ f b = white ∧ ∀ j, Z j → (shaded f j ↔ M j)

def thirdTable (x i b : V) (Z M : V → Prop) (T : Tables V) :=
  T.filter (thirdRow x i b Z M)

def bias (a : V) (T : Tables V) : ℤ :=
  (siteCount T a white : ℤ) - siteCount T a red

def maskedBias (x i a b : V) (Z M : V → Prop) (T : Tables V) : ℤ :=
  bias a (thirdTable x i b Z M T)

lemma third_allowed (m : thirdRow x i b Z M f) {g : V → Hue}
    (dk : ∀ j, g j = black ↔ f j = black) (dl : ∀ j, g j = blue ↔ f j = blue)
    (e : g b = f b) : thirdRow x i b Z M g := by
  refine ⟨(dk x).mpr m.1,(dk i).mpr m.2.1,e.trans m.2.2.1,?_⟩
  intro j h
  exact (or_congr (dk j) (dl j)).trans (m.2.2.2 _ h)

lemma bias_switch (m : thirdRow x i b Z M f)
    (q : ¬colourRoute E a b red f) :
    thirdRow x i b Z M (Kempe.switchAt (byList E) f white red a) := by
  exact third_allowed m
    (fun _ => Kempe.outside_paint_iff (by decide) (by decide) _ _ _)
    (fun _ => Kempe.outside_paint_iff (by decide) (by decide) _ _ _)
    (Kempe.paint_out q)

lemma same_shaded : ¬shaded f a ↔ Kempe.Two f white red a := by
  unfold shaded Kempe.Two
  rcases f a with ⟨_ | _,_ | _⟩ <;> decide

lemma bias_parts (a : V) (T : Tables V) (P : (V → Hue) → Prop) :
    bias a T = bias a (T.filter P) + bias a (T.filter (fun f => ¬ P f)) := by
  rw [bias,bias,bias,divide_site T white a P,divide_site T red a P]
  omega

variable [Fintype V]

def thirdSignal (E : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :=
  maskedBias x i a b Z M (validRows E)

lemma third_rows_iff :
    f ∈ thirdTable x i b Z M (validRows E) ↔ unlike E f ∧ thirdRow x i b Z M f := by
  simp only [thirdTable,validRows,Finset.mem_filter,Finset.mem_univ,true_and]

theorem third_signal_routes (E : Finset (V × V)) (x i a b : V) (Z M : V → Prop) :
    thirdSignal E x i a b Z M =
    bias a ((thirdTable x i b Z M (validRows E)).filter (colourRoute E a b red)) := by
  let T := thirdTable x i b Z M (validRows E)
  let N := T.filter fun f => ¬ colourRoute E a b red f
  have off : siteCount N a white = siteCount N a red := by
    apply equal_by_switch (R:=byList E)
    intro f h
    obtain ⟨t,u⟩ := Finset.mem_filter.mp h
    obtain ⟨m,p⟩ := third_rows_iff.mp t
    exact Finset.mem_filter.mpr ⟨third_rows_iff.mpr
      ⟨edge_list_iff.mpr (Kempe.switchAt_proper (edge_list_iff.mp m) _ _ _),bias_switch p u⟩,
      mt (Kempe.link_switchAt_iff _ _ _ _ _ _ _).mp u⟩
  have r : bias a N = 0 := by rw [bias,off,sub_self]
  exact (bias_parts a T (colourRoute E a b red)).trans (by rw [r,add_zero])

theorem third_path (t : thirdSignal E x i a b Z M ≠ 0) :
    ∃ f, unlike E f ∧ thirdRow x i b Z M f ∧ colourRoute E a b red f := by
  rw [third_signal_routes] at t
  let F := (thirdTable x i b Z M (validRows E)).filter (colourRoute E a b red)
  have n : F.Nonempty := by
    by_contra c
    change bias a F ≠ 0 at t
    simp [Finset.not_nonempty_iff_eq_empty.mp c,bias,siteCount] at t
  obtain ⟨f,h⟩ := n
  obtain ⟨s,p⟩ := Finset.mem_filter.mp h
  exact ⟨f,(third_rows_iff.mp s).1,(third_rows_iff.mp s).2,p⟩

end Xinghan.Plane
