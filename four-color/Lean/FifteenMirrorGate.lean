import FifteenMirrorWalk

/-!
一条至多三步的后续能单独指定一对入口与出口。因此只用能否回返这一个问题，也足以辨认整段过去在所有起点上的作用。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

/-- A short word with exactly one live path, from x to y. -/
def gate (x y : P) : List P :=
  if x=y then [x + .a,x,x + .b] else [y,x]

theorem gate_len (x y : P) : (gate x y).length≤3 := by
  unfold gate
  split <;> simp

theorem gate_action (x y t : P) : run (gate x y) t=if t=x then some y else none := by
  cases x <;> cases y <;> cases t <;> rfl

theorem gate_path : run (gate x y) i=some j ↔ i=x ∧ j=y := by
  rw [gate_action]
  by_cases e : i=x <;> simp [e,eq_comm]

theorem look : Returns (s++gate y x) ↔ run s x=some y := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,k,l⟩ := chain.mp h
    obtain ⟨rfl,rfl⟩ := gate_path.mp l
    exact k
  intro h
  exact ⟨x,chain.mpr ⟨y,h,gate_path.mpr ⟨rfl,rfl⟩⟩⟩

def Until (n : Nat) (s r : List P) : Prop :=
  ∀ u, u.length≤n → (Returns (s++u) ↔ Returns (r++u))

theorem enough (h : Until 3 s r) : run s=run r := by
  funext x
  have e (y : P) : run s x=some y ↔ run r x=some y := by
    rw [←look,←look]
    exact h _ (gate_len ..)
  cases a : run s x with
  | none =>
    cases b : run r x with
    | none => rfl
    | some j => exact (a.symm.trans ((e j).mpr b))
  | some i => exact ((e i).mp a).symm

theorem semantic : Same s r ↔ run s=run r := by
  constructor
  · intro h
    exact enough (fun u _ => h u)
  intro h u
  unfold Returns
  simp only [append,h]

theorem contexts : Same s r ↔ Until 3 s r := by
  exact ⟨fun h u _ => h u,fun h => semantic.mpr (enough h)⟩

theorem surround (h : Same s r) (u v : List P) : Same (u++s++v) (u++r++v) := by
  have t := semantic.mp h
  apply semantic.mpr
  have ueq : run (u++s)=run (u++r) := funext (fun x => by rw [append,append,t])
  funext x
  rw [append _ v,append (u++r) v,ueq]

end Xinghan.Marked.Mirror
