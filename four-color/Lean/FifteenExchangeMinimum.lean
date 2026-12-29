import FifteenExchangeProbe

/-!
任意有限对称零对角读数表。每次找一个亮格、扣一层、删两个位置。与任何别的表示比较，所得层数最少。
-/
namespace Xinghan.Marked.Exchange

variable {S : Type}
variable {s : List S} {a b i j : S} {w g : S → S → Bool}
variable {u v z : S → Bool}
variable [DecidableEq S] {l : List (Layer S)}

theorem minimum (n : Nat) (r : Realizes s w l) : (build n s w).length ≤ l.length := by
  induction n generalizing w s l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [build]
    cases j : focus s w with
    | none => exact Nat.zero_le _
    | some k =>
      obtain ⟨a,b⟩ := k
      obtain ⟨m,t,h⟩ := found j
      obtain ⟨u,e,v⟩ := deflate r m t h
      have g : Realizes (rest s a b) (clear w a b) u := fun _ i _ j =>
        v _ (List.mem_of_mem_erase (List.mem_of_mem_erase i)) _
          (List.mem_of_mem_erase (List.mem_of_mem_erase j))
      change (build n (rest s a b) (clear w a b)).length + 1 ≤ _
      rw [← e]
      exact Nat.add_le_add_right (ih g) _

def decompose (s : List S) (w : S → S → Bool) := build s.length s w

theorem shortest (h : Alt w) :
    Realizes s w (decompose s w) ∧ 2*(decompose s w).length ≤ s.length ∧
    ∀ r, Realizes s w r → (decompose s w).length ≤ r.length := by
  have z := build_ok (s := s) h (Nat.le_refl _)
  exact ⟨z.1,z.2,fun _ v => minimum _ v⟩

theorem marking_shortest (t s : List S) (ls : List (List S)) :
    let m := readPair (light t s ls)
    Realizes s m (decompose s m) ∧ 2*(decompose s m).length ≤ s.length ∧
    ∀ r, Realizes s m r → (decompose s m).length ≤ r.length :=
  shortest (alt_read t s ls)

theorem at_most_one (s : List S) (w : S → S → Bool) (h : Alt (readPair w)) :
    (decompose s (readPair w)).length ≤ 1 ↔ TwoRows s w := by
  obtain ⟨e,_,m⟩ := shortest (s := s) h
  constructor
  · intro n
    cases a : decompose s (readPair w) with
    | nil =>
      rw [a] at e
      refine ⟨fun _ => false,fun _ => false,fun i j k l g => ?_⟩
      simpa [readPair,g,sum,pair] using e _ j _ l
    | cons b r =>
      rw [a,List.length_cons] at n
      have z : r.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp z
      rw [a] at e
      exact ⟨b.1,b.2,fun _ j _ l g => by simpa [readPair,g,sum] using e _ j _ l⟩
  intro b
  obtain ⟨u,v,p⟩ := measured b
  exact m [(u,v)] (fun i j k l => by simpa [sum] using p _ j _ l)

end Xinghan.Marked.Exchange
