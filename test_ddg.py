import urllib.request, urllib.parse, re

query = "instagram"
url = f"https://html.duckduckgo.com/html/?q={urllib.parse.quote(query)}"
req = urllib.request.Request(url, headers={'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64)'})
html = urllib.request.urlopen(req).read().decode('utf-8')

# Print the first few hrefs to see what it looks like
links = re.findall(r'href="([^"]+)"', html)
for l in links[:15]:
    print(l)
