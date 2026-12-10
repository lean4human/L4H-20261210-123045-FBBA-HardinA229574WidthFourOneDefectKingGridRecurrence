# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s width-four one-defect king-grid recurrence (OEIS A229574)

## Original statement

    Let $a(n)$ count the colourings of a rectangle with $n$ rows and four columns by colours $0,1,2,3$ that have exactly one monochromatic bond and introduce colours in the order $0,1,2,3$ when the cells are read row by row, from left to right within each row. Does the following recurrence hold for every integer $n>7$?
    
    $$a(n)=6a(n-1)-13a(n-2)+12a(n-3)-4a(n-4).$$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229574 (entry dated 26 September 2013). The first line under FORMULA records the recurrence as empirical and does not name its contributor or date.
    
    > `Empirical: a(n) = 6*a(n-1) - 13*a(n-2) + 12*a(n-3) - 4*a(n-4) for n>7.`
    
    [OEIS A229574, FORMULA](https://oeis.org/A229574#:~:text=Empirical%3A%20a%28n%29%20%3D%206%2Aa%28n%2D1%29%20%2D%2013%2Aa%28n%2D2%29%20%2B%2012%2Aa%28n%2D3%29%20%2D%204%2Aa%28n%2D4%29%20for%20n%3E7.)

## Definitions and assumptions

    Bonds join cells one step apart horizontally, vertically, or along either diagonal. Each unordered bond is counted once, and the rectangle has free boundaries in both directions. A bond is monochromatic when its two cells have the same colour. A colour $b$ can occur only after every smaller colour has occurred. Colours may be unused, and the positions of the cells are fixed. The OEIS indexing begins at $n=1$. In the recurrence the counts are regarded as integers.
