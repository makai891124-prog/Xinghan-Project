import FifteenCompassHistory

/-!
完整的整坐标面积方案最小性。允许同时平移，若每条边单独把起点定为原点，天真相加会全部归零，单位三角形立即给出反例。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {l : List (Layer S)}

def AreaCorrect (s : List S) (w : S → S → Bool) (g : List (Grid S)) :=
  ∀ n, ∀ h : 0 < n, ∀ p : Fin n → S, Inside s p →
    holonomy (circuit h p w) = spin (low (totalArea h p g))

theorem correct_iff (g : List (Grid S)) :
    AreaCorrect s w g ↔ SameTours s w (sum (intLayers g)) := by
  simp only [AreaCorrect,SameTours,int_history]

variable [DecidableEq S]

def smallest (s : List S) (r : S) (w : S → S → Bool) :=
  expand (save r s w)

theorem minimum_area (q : Alt w) (m : r ∈ s) :
    AreaCorrect s w (smallest s r w) ∧
    ∀ g, AreaCorrect s w g → (smallest s r w).length ≤ g.length := by
  constructor
  · rw [correct_iff,smallest,expand_ok]
    exact cycle_match q r
  intro g t
  have a := cycle_least q m ((correct_iff g).mp t)
  simpa only [smallest,expand,intLayers,List.length_map] using a

theorem minimum_lights (t s : List S) (ls : List (List S)) (m : r ∈ s) :
    let h := readPair (light t s ls)
    AreaCorrect s h (smallest s r h) ∧
    ∀ g, AreaCorrect s h g → (smallest s r h).length ≤ g.length :=
  minimum_area (alt_read t s ls) m

omit [DecidableEq S] in
theorem local_origin (x y : S → Int) (i j : S) :
    det (fun a => x a - x i) (fun a => y a - y i) i j = 0 := by
  simp [det]

def cornerX (i : Fin 3) : Int := if i.val = 1 then 1 else 0
def cornerY (i : Fin 3) : Int := if i.val = 2 then 1 else 0

theorem unit_triangle :
    twiceArea (by decide : 0 < 3) (fun i => i) cornerX cornerY = 1 := by decide

end Xinghan.Marked.Compass
