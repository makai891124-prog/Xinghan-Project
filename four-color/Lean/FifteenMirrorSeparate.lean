import FifteenMirrorWeight

/-!
各环代表上的点数可以任取。只要固定各条虚线的取值，全部回返的相位和就严格分解成每条环的一个因子。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

theorem tails (w : apart (e::L) M) (k : e∉L) : apart L (M++[e]) := by
  intro x hx u
  rcases List.mem_append.mp u with h|h
  · exact w x (List.mem_cons_of_mem _ hx) h
  have eq := List.mem_singleton.mp h
  exact k (eq ▸ hx)

theorem transport [DecidableEq E] {e : E} (k : e∉M) (h : Agree b (put e i f) (M++[e])) :
    Agree b f M ∧ b e=i := by
  refine ⟨fun x t => ?_,?_⟩
  · exact (h x (List.mem_append_left _ t)).trans (put_off (fun z : x=e => k (z ▸ t)) _ _)
  exact (h e (List.mem_append_right _ List.mem_cons_self)).trans (put_at ..)

theorem pull (i : P) (a u v w k : Q) :
    step i (a*u*k) (a*v*k) (a*w*k)=a*(step i u v w*k) := by
  rw [step_right,step_scale,massoc]

variable [DecidableEq E]

theorem separated (d : E → P)
    (hs : s.Nodup) (n : (D.map Prod.fst).Nodup)
    (u : D.map Prod.fst⊆s) (w : apart (D.map Prod.fst) M)
    (a : Q) (z : ∀ c, Agree c b M →
      read s (inspect (M++D.map Prod.fst) c ρ) bare=a * signal D c) :
    read s (inspect M b ρ) (paint d (D.map Prod.fst))=a*amount d D := by
  induction D generalizing M b a with
  | nil =>
    rw [List.map_nil,paint,amount]
    simpa [signal] using z b (fun _ _ => rfl)
  | cons v D ih =>
    obtain ⟨e,r⟩ := v
    rw [List.map_cons] at n w u z ⊢
    obtain ⟨p,g⟩ := List.nodup_cons.mp n
    have k := w e List.mem_cons_self
    have lower (i : P) :
        read s (inspect (M++[e]) (put e i b) ρ) (paint d (D.map Prod.fst)) =
          a*valAt r i*amount d D := by
      apply ih g (fun _ t => u (List.mem_cons_of_mem _ t)) (tails w p)
      intro c hc
      obtain ⟨f,bv⟩ := transport k hc
      rw [List.append_assoc,List.singleton_append,z c f,signal_cons,bv,massoc]
    rw [paint,open_one hs (u List.mem_cons_self) k,lower,lower,lower,pull,amount,factor]

omit [DecidableEq E] in
theorem inspect_order (L M : List E) (b : E → P) (ρ : Row E) :
    inspect (L++M) b ρ=inspect (M++L) b ρ := by
  apply on_same
  intro c
  have eq (e : E) : e∈L++M ↔ e∈M++L := by simp [or_comm]
  simp only [Agree,eq]

theorem exact_factor (l : Layout B) (f d : E → P) :
    read (names (web B)) (inspect (wires B) f (test (web B))) (paint d (chairs B))=
    amount d (tickets f B) := by
  have n := (seats B).nodup l.1
  have u : chairs B ⊆ names (web B) := fun x t => (reg ..).mpr (.inl (chairs_in B t))
  have w : apart (chairs B) (wires B) := fun x t => l.2 x (chairs_in B t)
  have h : ∀ c, Agree c f (wires B) →
      read (names (web B))
        (inspect (wires B++(tickets f B).map Prod.fst) c (test (web B))) bare =
        1 * signal (tickets f B) c := by
    intro c p
    rw [chairs_eq,inspect_order,pinned l,records_eq p,one_mul]
  rw [←chairs_eq B f] at n u w ⊢
  exact (separated d (names_nodup _) n u w 1 h).trans (one_mul _)

end Xinghan.Marked.Mirror
