import FifteenMirrorCost

/-!
十七种作用各出现一次，最少总计七十二次观测。先问不接后续能否闭合，再分开辨别对角与非对角情形，同时达到最坏五问。
-/
namespace Xinghan.Marked.Mirror

def kinds : List Mark := (List.range 17).map decode

theorem kinds_len : kinds.length=17 := by rw [kinds,List.length_map,List.length_range]
theorem kinds_ok : kinds.Nodup := by decide
theorem every (d : Mark) : d∈kinds :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr (rank_bound d),decode_rank _⟩

def missed := right .unit kinds

theorem first (q : Mark) (h : q≠.unit) : (left q kinds).length≤6 := by
  cases q with
  | unit => contradiction
  | void => decide
  | one i j => cases i <;> cases j <;> decide
  | two i p => cases i <;> cases p <;> decide

theorem second (q : Mark) : (left q missed).length≤3 := by
  cases q with
  | unit | void => decide
  | one i j => cases i <;> cases j <;> decide
  | two i p => cases i <;> cases p <;> decide

theorem branches {q : Mark} {U V : Tree} {L : List Mark}
    (n : L.Nodup) (h : Used (.ask q U V) L) (k m : Nat) :
    L.length+(k+1)*(left q L).length+(m+1)*(right q L).length ≤
      cost (.ask q U V) L + 2^k + 2^m := by
  have a := rate U (show (left q L).Nodup from n.filter _) (yes_used h) k
  have b := rate V (show (right q L).Nodup from n.filter _) (no_used h) m
  rw [bill]
  omega

theorem no_cost (T : Tree) (h : Used T missed) : 35≤cost T missed := by
  have u : missed.Nodup := kinds_ok.filter (fun x => !query x .unit)
  have l : missed.length=10 := rfl
  cases T with
  | leaf d => have := small u h; omega
  | ask q a b =>
    have t := branches u h 2 3
    have z := length_split q missed
    have j := second q
    omega

theorem total_min (T : Tree) (good : solves T) : 72≤cost T kinds := by
  have h : Used T kinds := fun _ _ => good _
  have l := kinds_len
  cases T with
  | leaf d => have := small kinds_ok h; omega
  | ask q a b =>
    by_cases e : q=.unit
    · subst q
      have p : (left .unit kinds).length=7 := rfl
      have r := rate a (show (left .unit kinds).Nodup from kinds_ok.filter _) (yes_used h) 3
      have f := no_cost b (no_used h)
      unfold missed at f
      rw [bill]
      omega
    have t := branches kinds_ok h 3 4
    have z := length_split q kinds
    have j := first q e
    omega

/-- Here one knows one or both directions are possible. -/
def connected_pair (i : P) : Tree :=
  let x := i+.a
  let y := i+.b
  let q := Mark.one x y
  let r := Mark.one y x
  .ask q (.ask r (.leaf (.two i true)) (.leaf r)) (.leaf q)

def preferred : Tree :=
  .ask .unit diagonal
    (.ask (.two .z true) (connected_pair .z)
      (.ask (.two .a true) (connected_pair .a) (arrows .b)))

theorem preferred_ok : solves preferred := by
  intro d
  cases d with
  | unit | void => rfl
  | two i p => cases i <;> cases p <;> rfl
  | one i j => cases i <;> cases j <;> rfl

theorem joint : solves preferred ∧ depth preferred=5 ∧ cost preferred kinds=72 ∧
    ∀ T, solves T → depth preferred≤depth T ∧ cost preferred kinds≤cost T kinds :=
  ⟨preferred_ok,rfl,rfl,fun T h => ⟨at_least_five T h,total_min T h⟩⟩

end Xinghan.Marked.Mirror
