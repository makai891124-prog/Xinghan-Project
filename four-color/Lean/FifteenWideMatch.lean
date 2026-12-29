import FifteenWidePrefix

/-!
只核对盘号与重数。行的顺序和行内字母的顺序不影响乘积。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {a b h : List (List S)} {le : S → S → Bool}

omit [DecidableEq S] in
theorem perm_wire (e : l.Perm k) (c : S → P) : wire l c = wire k c := by
  induction e with
  | nil => rfl
  | cons _ _ ih => rw [wire,wire,ih]
  | swap x y l => simp only [wire]; rw [← assocQ,plusQ (exp (c y)),assocQ]
  | trans _ _ i j => exact i.trans j

def slot (le : S → S → Bool) (i : S) : List S → List S
  | [] => [i]
  | j::r => if le i j then i::j::r else j::slot le i r

def ordered (le : S → S → Bool) : List S → List S
  | [] => []
  | i::r => slot le i (ordered le r)

omit [DecidableEq S] in
theorem slot_perm (le : S → S → Bool) (i : S) (r : List S) :
    (slot le i r).Perm (i::r) := by
  induction r with
  | nil => exact List.Perm.refl _
  | cons j r ih =>
    rw [slot]
    split
    · exact List.Perm.refl _
    exact (ih.cons _).trans (List.Perm.swap _ _ _)

omit [DecidableEq S] in
theorem ordered_perm (le : S → S → Bool) (r : List S) : (ordered le r).Perm r := by
  induction r with
  | nil => exact List.Perm.refl _
  | cons i r ih =>
    rw [ordered]
    exact (slot_perm _ _ _).trans (ih.cons _)

def canon (le : S → S → Bool) (a : List (List S)) :=
  a.map fun r => ordered le (cancelSeeds r)

theorem canon_gates (le : S → S → Bool) (ls : List (List S)) (c : S → P) :
    gates (canon le ls) c = gates ls c := by
  induction ls with
  | nil => rfl
  | cons r ls ih =>
    change gates ((ordered le (cancelSeeds r))::canon le ls) c = _
    rw [gates,perm_wire (ordered_perm _ _),cancel_wire,ih,gates]

def same (le : S → S → Bool) (ls gs : List (List S)) : Bool :=
  (canon le ls).isPerm (canon le gs)

theorem same_length (p : same le ls gs = true) : ls.length = gs.length := by
  simpa [canon] using (List.isPerm_iff.mp p).length_eq

theorem same_value (p : same le ls gs = true) (s : List S) (d : S → Nat) :
    doubled s ls d = doubled s gs d := by
  have k : gates ls = gates gs := by
    funext c
    rw [← canon_gates le ls,← canon_gates le gs]
    exact gate_perm (List.isPerm_iff.mp p) c
  rw [doubled,doubled,k]

theorem packet_exact (n : (x::s).Nodup) (q : used (x::s) ls)
    (u : used s (l::a)) (v : used s b) (w : used (x::s) h)
    (c : Clean (l::a)) (r : Clean b) (g : Clean h)
    (y : same le ls (packet x l a b h) = true) :
    Exact [x] s ls (shorter x l a b h) := by
  refine ⟨n,q,shorter_used u v w g,shorter_clean _ _ _ r g,?_,?_⟩
  · rw [same_length y,shorter_length]
    rfl
  intro d z o e
  obtain ⟨f,ns⟩ := List.nodup_cons.mp n
  rw [same_value y]
  apply shorten f ns (z x List.mem_cons_self) o u v w c r g
  rw [degreeZero,← same_length y]
  exact e

theorem wide_rank (n : (t++x::s).Nodup) (q : used (t++x::s) ls)
    (j : Clean ls) (m : reduce t ls = some gs)
    (u : used s (l::a)) (v : used s b) (w : used (x::s) h)
    (c : Clean (l::a)) (r : Clean b) (g : Clean h)
    (y : same le gs (packet x l a b h) = true) :
    (∃ d, Available (t++[x]) s ls d) ↔ Onto (shorter x l a b h) := by
  exact (extend n j q m (packet_exact (List.pairwise_append.mp n).2.1
    (reduced j q m).2.1 u v w c r g y)).rank

end Xinghan.Marked.Wide
