import Std
import FormalConjecturesForMathlib.Data.Nat.Full

/-!
# A bounded refutation for Erdos 366, weaker R1.H1

The statements below expand H1 and H2 exactly. No import of the
conjecture itself is required. Lean 4.33.1, use -s 131072.
-/

namespace Erdos366Wide

/-- A one-sided screen. The fuel-zero branch returns true, so even
insufficient fuel cannot create a false negative. -/
def screen (x : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | f+1, y, d =>
    if y ≤ 1 then true
    else if y % d == 0 then
      if x % (d*d*d) == 0 then screen x f (y/d) d else false
    else screen x f y (d+1)

/-- Multiply 2^h consecutive numbers starting with 2^h*k+1. -/
def bigProd : Nat → Nat → Nat
  | 0, k => k+1
  | h+1, k => bigProd h (2*k) * bigProd h (2*k+1)

def limit := 1000000000001

/-- Necessary conditions on the even endpoint. First test divisibility by 8,
then divisibility into (16384!)^12, then run the small-factor screen. -/
def hit (x : Nat) : Bool :=
  x % 8 == 0 && ((bigProd 14 0 % x)^12 % x == 0) && screen x 16430 x 2

def neighbor (z : Nat) : Bool :=
  1 < z && (hit (z-1) || hit (z+1))

/-- At depth h and index k, test odd bases 2*m+1 where
2^h*k <= m < 2^h*(k+1). All factors in the unfinished product are positive. -/
def tree (x e : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0, k => x * (2*k+1)^e ≤ limit && f (x * (2*k+1)^e)
  | h+1, k =>
    x * (2*(2^(h+1)*k)+1)^e ≤ limit &&
      (tree x e f h (2*k) || tree x e f h (2*k+1))

def inn (x : Nat) := tree x 3 neighbor 13 0
def mid (x : Nat) := tree x 4 inn 9 0
def allOdd := tree 1 5 mid 7 0

set_option maxHeartbeats 50000000 in
theorem done : allOdd = false := by decide +kernel

def Cubes (x : Nat) : Prop :=
  ∀ y : Nat, 1 < y → y ∣ x → ∃ p : Nat, 2 ≤ p ∧ p ∣ y ∧ p^3 ∣ x

theorem cubesOfFull {x : ℕ} (hx : 0 < x) (full : Nat.Full 3 x) : Cubes x := by
  intro y hy hd
  obtain ⟨p,hp,hpy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hpx := Nat.dvd_trans hpy hd
  exact ⟨p, hp.two_le, hpy, full p (hp.mem_primeFactors hpx (Nat.ne_of_gt hx))⟩

def Shape (x : ℕ) := ∃ a b c : ℕ, x = c^5 * b^4 * a^3

/-- Remove p^3 if the exponent is three or at least six. Otherwise
remove exactly p^4 or p^5. In all cases the quotient remains 3-full. -/
theorem shape_of_full {x : ℕ} (hx : 0 < x) (hf : Nat.Full 3 x) : Shape x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases one : x = 1
    · exact ⟨1,1,1,by subst x; rfl⟩
    obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd one
    have h3 := hf p (hp.mem_primeFactors hpx (Nat.ne_of_gt hx))
    have cut : ∃ e : ℕ, (e = 3 ∨ e = 4 ∨ e = 5) ∧ p^e ∣ x ∧
        (¬ p^(e+1) ∣ x ∨ p^(e+3) ∣ x) := by
      by_cases h4 : p^4 ∣ x
      · by_cases h5 : p^5 ∣ x
        · by_cases h6 : p^6 ∣ x
          · exact ⟨3, Or.inl rfl, h3, Or.inr h6⟩
          · exact ⟨5, Or.inr (Or.inr rfl), h5, Or.inl h6⟩
        · exact ⟨4, Or.inr (Or.inl rfl), h4, Or.inl h5⟩
      · exact ⟨3, Or.inl rfl, h3, Or.inl h4⟩
    obtain ⟨e,he,⟨m,hm⟩,hrest⟩ := cut
    have pos : 0 < m := by
      by_contra h
      have eq : m = 0 := by omega
      simp [eq] at hm
      omega
    have high := Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
    rw [Nat.pow_one] at high
    have lt : m < x := by
      have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hp.one_lt high) pos
      rw [Nat.one_mul] at this
      omega
    have full : Nat.Full 3 m := by
      intro q hq
      obtain ⟨prime,hd,_⟩ := Nat.mem_primeFactors.mp hq
      by_cases eq : q = p
      · subst q
        rcases hrest with h|h
        · exfalso
          apply h
          rw [hm, Nat.pow_succ]
          exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd
        · rw [hm, Nat.pow_add] at h
          exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) h
      · have hd' : q ∣ x := by rw [hm]; exact Nat.dvd_mul_left_of_dvd hd _
        have hh := hf q (prime.mem_primeFactors hd' (Nat.ne_of_gt hx))
        rw [hm] at hh
        exact (Nat.coprime_pow_primes 3 e prime hp eq).dvd_of_dvd_mul_left hh
    obtain ⟨a,b,c,habc⟩ := ih m lt pos full
    rw [hm,habc]
    rcases he with rfl|rfl|rfl
    · exact ⟨p*a,b,c,by rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_comm]⟩
    · exact ⟨a,p*b,c,by rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩
    · exact ⟨a,b,p*c,by rw [Nat.mul_pow]; simp only [Nat.mul_comm, Nat.mul_left_comm]⟩

theorem size {a b c x : ℕ} (hx : 0 < x) (eq : x = c^5 * b^4 * a^3) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ a^3 ≤ x ∧ b^4 ≤ x ∧ c^5 ≤ x := by
  have h : 0 < a ∧ 0 < b ∧ 0 < c := by
    by_contra hh
    have z : a = 0 ∨ b = 0 ∨ c = 0 := by omega
    rcases z with e|e|e <;> simp [e] at eq <;> omega
  refine ⟨h.1,h.2.1,h.2.2, Nat.le_of_dvd hx ?_, Nat.le_of_dvd hx ?_, Nat.le_of_dvd hx ?_⟩
  · rw [eq]; exact Nat.dvd_mul_left _ _
  · rw [eq]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  · rw [eq]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _

theorem retain {x : Nat} (big : Cubes x)
    (f y d : Nat) (hy : y ∣ x) (hd : 2 ≤ d)
    (first : ∀ p, 2 ≤ p → p ∣ y → d ≤ p) : screen x f y d = true := by
  induction f generalizing y d with
  | zero => rfl
  | succ f ih =>
    by_cases small : y ≤ 1
    · simp [screen, small]
    by_cases div : y % d = 0
    · have hdy := Nat.dvd_of_mod_eq_zero div
      obtain ⟨q,hq,hqd,hqx⟩ := big d (by omega) (Nat.dvd_trans hdy hy)
      have de : d = q := Nat.le_antisymm (first q hq (Nat.dvd_trans hqd hdy))
        (Nat.le_of_dvd (by omega) hqd)
      have good : x % (d*d*d) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        simpa [de, Nat.pow_succ] using hqx
      have sub := Nat.div_dvd_of_dvd hdy
      have recu := ih (y/d) d (Nat.dvd_trans sub hy) hd
        (fun r hr hrd => first r hr (Nat.dvd_trans hrd sub))
      simpa [screen, small, div, good] using recu
    · have next : ∀ p, 2 ≤ p → p ∣ y → d+1 ≤ p := by
        intro r hr hry
        have h := first r hr hry
        have ne : d ≠ r := by
          intro e
          subst r
          exact div (Nat.mod_eq_zero_of_dvd hry)
        omega
      simpa [screen, small, div] using ih y (d+1) hy (by omega) next

/-- The product over the whole block is divisible by each block member. -/
theorem blockDiv {m : ℕ} (h k : ℕ) (l : 2^h*k < m) (r : m ≤ 2^h*(k+1)) :
    m ∣ bigProd h k := by
  induction h generalizing k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at l r
    rw [bigProd, show k+1 = m by omega]
  | succ h ih =>
    rw [bigProd]
    by_cases left : m ≤ 2^h*(2*k+1)
    · apply Nat.dvd_mul_right_of_dvd
      exact ih (2*k) (by rw [Nat.pow_succ, Nat.mul_assoc] at l; exact l) left
    · apply Nat.dvd_mul_left_of_dvd
      apply ih (2*k+1) (by omega)
      rw [Nat.pow_succ, Nat.mul_assoc] at r
      rw [show 2*k+1+1 = 2*(k+1) by omega]
      exact r

theorem bigDiv {x : ℕ} (pos : 0 < x) (lim : x ≤ limit) (full : Nat.Full 3 x) :
    x ∣ (bigProd 14 0)^12 := by
  obtain ⟨a,b,c,e⟩ := shape_of_full pos full
  obtain ⟨pa,pb,pc,ha,hb,hc⟩ := size pos e
  have h : ∀ m d : ℕ, 0 < m → 3 ≤ d → m^d ≤ x → m ∣ bigProd 14 0 := by
    intro m d hm hd top
    apply blockDiv
    · simpa
    apply Nat.le_of_not_lt
    intro no
    have L := Nat.le_trans (Nat.pow_le_pow_left no 3) (Nat.pow_le_pow_right hm hd)
    have bot : limit < (2^14 * (0+1)+1 : ℕ)^3 := by decide
    exact (Nat.not_lt_of_le (Nat.le_trans L (Nat.le_trans top lim))) bot
  rw [e, show (12 : ℕ) = 5+4+3 by decide, Nat.pow_add, Nat.pow_add]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (h c 5 pc (by decide) hc) 5)
    (pow_dvd_pow_of_dvd (h b 4 pb (by decide) hb) 4)) (pow_dvd_pow_of_dvd (h a 3 pa (by decide) ha) 3)

theorem evenOk {x : ℕ} (pos : 0 < x) (lim : x ≤ limit) (full : Nat.Full 3 x)
    (even : x % 2 = 0) : hit x = true := by
  have t := full 2 (Nat.prime_two.mem_primeFactors (Nat.dvd_of_mod_eq_zero even) (Nat.ne_of_gt pos))
  have t' : x % 8 = 0 := Nat.mod_eq_zero_of_dvd t
  have u := Nat.mod_eq_zero_of_dvd (bigDiv pos lim full)
  rw [Nat.pow_mod] at u
  have v := retain (cubesOfFull pos full) 16430 x 2 (Nat.dvd_refl x) (by decide) (fun _ h _ => h)
  simp only [hit, t', u, v, beq_self_eq_true, Bool.true_and]

theorem visit {m x e : ℕ} {f : ℕ → Bool}
    (hi : x*(2*m+1)^e ≤ limit) (yes : f (x*(2*m+1)^e) = true)
    (h k : ℕ) (l : 2^h*k ≤ m) (r : m < 2^h*(k+1)) :
    tree x e f h k = true := by
  induction h generalizing k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at l r
    have ek : k = m := by omega
    subst k
    simp [tree,hi,yes]
  | succ h ih =>
    rw [tree, Bool.and_eq_true, Bool.or_eq_true]
    constructor
    · exact decide_eq_true (Nat.le_trans (Nat.mul_le_mul_left x
        (Nat.pow_le_pow_left (show 2*(2^(h+1)*k)+1 ≤ 2*m+1 by omega) e)) hi)
    by_cases hm : m < 2^h*(2*k+1)
    · left
      exact ih (2*k) (by rw [Nat.pow_succ, Nat.mul_assoc] at l; exact l) hm
    · right
      apply ih (2*k+1) (by omega)
      rw [Nat.pow_succ, Nat.mul_assoc] at r
      rw [show 2*k+1+1 = 2*(k+1) by omega]
      exact r

theorem visitOdd {a x e : ℕ} {f : ℕ → Bool} (odd : a % 2 = 1) (small : a^e ≤ limit)
    (hi : x*a^e ≤ limit) (yes : f (x*a^e) = true)
    (h : ℕ) (cap : limit < (2 * 2^h)^e) : tree x e f h 0 = true := by
  have top : a < 2 * 2^h := by
    apply Nat.lt_of_not_ge
    intro hh
    exact Nat.not_lt_of_le (Nat.le_trans (Nat.pow_le_pow_left hh e) small) cap
  have eq : 2*(a/2)+1 = a := by omega
  apply visit (m := a / 2)
  · rw [eq]; exact hi
  · rw [eq]; exact yes
  · simp
  · rw [Nat.mul_one]
    omega

theorem oddOk {v : ℕ} (pv : 1 < v) (ll : v ≤ limit) (fv : Nat.Full 3 v)
    (odd : v % 2 = 1) (neighborOk : neighbor v = true) : allOdd = true := by
  obtain ⟨a,b,c,e⟩ := shape_of_full (by omega) fv
  obtain ⟨pa,pb,pc,ha,hb,hc⟩ := size (by omega) e
  have anyOdd : ∀ m : ℕ, m ∣ v → m % 2 = 1 := by
    intro m hm
    by_cases h : m % 2 = 0
    · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hm)
      omega
    omega
  have dv : c^5*b^4 ∣ v := by rw [e]; exact Nat.dvd_mul_right _ _
  have av := anyOdd a (Nat.dvd_trans ((show a ∣ a^3 by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _))
    (by rw [e]; exact Nat.dvd_mul_left _ _))
  have bv := anyOdd b (Nat.dvd_trans ((show b ∣ b^4 by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _))
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) dv))
  have cv := anyOdd c (Nat.dvd_trans ((show c ∣ c^5 by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _))
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) dv))
  have inner : inn (c^5*b^4) = true := by
    apply visitOdd av (Nat.le_trans ha ll) _ _ 13 (by decide)
    · rw [← e]; exact ll
    · rw [← e]; exact neighborOk
  have middle : mid (c^5) = true := by
    apply visitOdd bv (Nat.le_trans hb ll) _ inner 9 (by decide)
    exact Nat.le_trans (Nat.le_of_dvd (by omega) dv) ll
  apply visitOdd cv (Nat.le_trans hc ll) _ _ 7 (by decide)
  · rw [Nat.one_mul]; exact Nat.le_trans hc ll
  · rw [Nat.one_mul]; exact middle

theorem candidate {n : ℕ} (pos : 0 < n) (bound : n ≤ 1000000000000)
    (hl : Nat.Full 3 n) (hr : Nat.Full 3 (n+1)) : allOdd = true := by
  by_cases even : n % 2 = 0
  · have good := evenOk pos (by unfold limit; omega) hl even
    have big : 1 < n+1 := by omega
    apply oddOk big (by unfold limit; omega) hr (by omega)
    simp [neighbor,big,good]
  · have good := evenOk (Nat.succ_pos n) (by unfold limit; omega) hr (by omega)
    have big : 1 < n := by
      by_cases e : n = 1
      · subst n
        have t : hit (1+1) = false := by decide
        rw [t] at good
        contradiction
      omega
    apply oddOk big (by unfold limit; omega) hl (by omega)
    simp [neighbor,big,good]

theorem noPairToTrillion :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 1000000000000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n, hp, hb, h₀, h₁⟩
  have yes := candidate hp hb h₀ h₁
  rw [done] at yes
  contradiction

theorem not_R1_H1 :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1) := by
  rintro ⟨n, hn, hb, h₀, h₁⟩
  exact noPairToTrillion ⟨n, hn, by omega, h₀, h₁⟩

theorem weak_iff_R1_H2 :
    (∃ n > 0, Nat.Full 3 n ∧ Nat.Full 3 (n + 1)) ↔
    (∃ n : ℕ, 100000 < n ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)) := by
  constructor
  · rintro ⟨n, hn, h₀, h₁⟩
    have h : ¬ n ≤ 100000 :=
      fun hbound => not_R1_H1 ⟨n, hn, hbound, h₀, h₁⟩
    exact ⟨n, Nat.lt_of_not_ge h, h₀, h₁⟩
  · rintro ⟨n, hn, h₀, h₁⟩
    exact ⟨n, by omega, h₀, h₁⟩

theorem weak_iff_above_trillion :
    (∃ n > 0, Nat.Full 3 n ∧ Nat.Full 3 (n+1)) ↔
    (∃ n : ℕ, 1000000000000 < n ∧ Nat.Full 3 n ∧ Nat.Full 3 (n+1)) := by
  constructor
  · rintro ⟨n, hn, h₀, h₁⟩
    have h : ¬ n ≤ 1000000000000 :=
      fun hbound => noPairToTrillion ⟨n, hn, hbound, h₀, h₁⟩
    exact ⟨n, Nat.lt_of_not_ge h, h₀, h₁⟩
  · rintro ⟨n, hn, h₀, h₁⟩
    exact ⟨n, by omega, h₀, h₁⟩

end Erdos366Wide

#print axioms Erdos366Wide.noPairToTrillion
#print axioms Erdos366Wide.weak_iff_above_trillion
#print axioms Erdos366Wide.not_R1_H1
#print axioms Erdos366Wide.weak_iff_R1_H2
