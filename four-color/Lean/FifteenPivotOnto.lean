import FifteenPivotRead

/-!
把所有线性行同时读成比特。满行秩用任意目标串都有原像来表述。
-/
namespace Xinghan.Marked.Pivot

variable {S : Type}

def bit : List S → (S → Bool) → Bool
  | [], _ => false
  | a::l, c => c a ^^ bit l c

def signal (ls : List (List S)) (c : S → Bool) := ls.map (fun l => bit l c)

def Onto (ls : List (List S)) := ∀ a : List Bool, a.length = ls.length →
  ∃ c, signal ls c = a

theorem transfer {A B : Type} {s t : List A} (p : s.Perm t) (w : List B)
    (n : w.length = t.length) :
    ∃ u : List B, u.length = s.length ∧ ∀ f : A → B, s.map f = u → t.map f = w := by
  induction p generalizing w with
  | nil => exact ⟨w,n,fun _ m => m⟩
  | cons a p ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain ⟨y,h,k⟩ := ih w (Nat.succ.inj n)
      refine ⟨b::y,by simp [h],?_⟩
      intro f m
      rw [List.map_cons,List.cons.injEq] at m ⊢
      exact ⟨m.1,k _ m.2⟩
  | swap a b l =>
    match w with
    | [] | [_] => simp at n
    | d::e::w =>
      refine ⟨e::d::w,by simpa using n,?_⟩
      intro f m
      simp only [List.map_cons,List.cons.injEq] at m ⊢
      exact ⟨m.2.1,m.1,m.2.2⟩
  | trans _ _ a b =>
    obtain ⟨u,h,k⟩ := b w n
    obtain ⟨v,m,l⟩ := a u h
    exact ⟨v,m,fun f j => k f (l f j)⟩

variable {ls gs : List (List S)} {l s t : List S} {x : S}

theorem onto_perm (p : (ls.map bit).Perm (gs.map bit)) (o : Onto ls) : Onto gs := by
  intro v e
  obtain ⟨u,m,h⟩ := transfer p v (by rw [List.length_map,e])
  obtain ⟨c,d⟩ := o u (by simpa only [List.length_map] using m)
  refine ⟨c,?_⟩
  have z := h (fun q => q c)
  simp only [List.map_map,Function.comp_def] at z
  exact z d

theorem signal_append (ls gs : List (List S)) (c : S → Bool) :
    signal (ls++gs) c = signal ls c ++ signal gs c := List.map_append

theorem split_target (ls gs : List (List S)) (w : List Bool)
    (h : w.length = ls.length + gs.length) :
    ∃ a b : List Bool, w = a++b ∧ a.length = ls.length ∧ b.length = gs.length :=
  ⟨w.take ls.length,w.drop ls.length,(List.take_append_drop _ _).symm,
    by rw [List.length_take]; omega,by rw [List.length_drop]; omega⟩

theorem signal_len (ls : List (List S)) (c : S → Bool) :
    (signal ls c).length = ls.length := List.length_map _

theorem signal_split (ls gs : List (List S)) (c : S → Bool) {a b : List Bool}
    (h : a.length = ls.length) (m : signal (ls++gs) c = a++b) :
    signal ls c = a ∧ signal gs c = b := by
  rw [signal_append] at m
  have v := congrArg (List.take ls.length) m
  rw [List.take_append_of_le_length (by simp only [signal_len,Nat.le_refl]),List.take_append_of_le_length (by omega)] at v
  have u : signal ls c = a := by
    simpa only [List.take_of_length_le (by simp only [signal_len,Nat.le_refl] : (signal ls c).length ≤ ls.length),
      List.take_of_length_le (Nat.le_of_eq h)] using v
  rw [u] at m
  exact ⟨u,List.append_cancel_left m⟩

end Xinghan.Marked.Pivot
